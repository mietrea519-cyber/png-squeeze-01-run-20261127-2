// png-squeeze-01 — squeeze screenshots into the smallest lossless PNG.
//
// Reads every /input/<id>/image.png (a stored RGBA PNG, 1280x720) and writes
// /output/<id>/image.png holding the exact same pixels in as few bytes as it
// can. Pure Node 22, no dependencies, one wall budget shared across the set.
//
// How it wins bytes:
//   - Colour-type reduction: a palette (type 3, transparent entries first) when
//     the image holds at most 256 colours; grey (type 0) or grey+alpha (type 4)
//     when every pixel is grey; a tRNS key instead of an alpha channel when a
//     single fully-transparent value is the only non-opaque one; RGB/RGBA else.
//   - Filter choice per row: the minimum-sum heuristic, the fewest-distinct-
//     byte-pairs heuristic, fixed filters, and brute force (each of the five
//     filters weighed by a real deflate of the row after the 32 KiB before it).
//   - The winning filtered stream is deflated at zlib levels 6 and 9, trying
//     the default, filtered and RLE strategies, keeping the smallest.
//   - Then an optimal-parse DEFLATE encoder (shortest-path LZ77 under the
//     block's real Huffman bit costs, iterated twice, hash chains with the
//     shortest distance per length) re-compresses the winning stream once per
//     image when the wall allows; it is verified by re-inflation and only
//     kept when it is smaller than zlib's stream.
//   - Only IHDR, PLTE, tRNS, IDAT and IEND are written, one IDAT, bit depth 8.
//   - The output directory is never deleted (on the grader /output is a mount
//     point); only its contents are created or overwritten.

import { deflateSync, inflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const START = Date.now();
const WALL_MS = 52000; // the set's wall is 60 s; keep a margin
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function elapsed() {
  return Date.now() - START;
}

// ---------------------------------------------------------------- PNG codec

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

/** Paeth predictor of PNG filter 4. */
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

/**
 * Filter one row: `cur` (stride samples), `prev` the row above or null,
 * into `out` (stride bytes). bpp is the bytes of one pixel.
 */
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

/** Sum of a filtered row's bytes read as signed values, absolute. */
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/** How many distinct pairs of neighbouring bytes a filtered row holds. */
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

/**
 * Decode a stored PNG (colour type 6, any filter) to RGBA. Throws on bad input.
 */
function decodePng(bytes) {
  const sig = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (bytes[i] !== sig[i]) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = -1;
  const idat = [];
  while (at + 8 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      colourType = data[9];
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported PNG');
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
  }
  if (colourType !== 6) throw new Error('expected colour type 6, got ' + colourType);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const stride = width * 4;
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      rgba.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        rgba[o + i] = raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= 4 ? rgba[o + i - 4] : 0;
        const b = y > 0 ? rgba[p + i] : 0;
        const c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
        rgba[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else {
      throw new Error('bad filter type ' + ft);
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- analysis

/** What the image holds: opaque, grey, and its colours when at most 256. */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r * 256 + g) * 256 + b) * 256 + a;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else {
        counts.set(key, k + 1);
      }
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.entries()].map(([key, count]) => ({
      rgba: [(key >>> 24) & 255, (key >>> 16) & 255, (key >>> 8) & 255, key & 255],
      word: key,
      count,
    }));
  }
  return { opaque, grey, colours };
}

/**
 * The one fully transparent value the image may key by tRNS instead of an
 * alpha channel: every pixel opaque or that exact value at alpha 0, and no
 * opaque pixel of the same value. Null when there is none.
 */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

/** Palette entries in the order a trial writes them: transparent first, then by `order`. */
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

/** The palette form: {plte, trns, indices}. */
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] * 256 + rgba[d + 1]) * 256 + rgba[d + 2]) * 256 + rgba[d + 3];
    indices[i] = index.get(key);
  }
  return { plte, trns, indices };
}

/** The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA. */
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) {
      out[s] = rgba[d];
    } else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// ---------------------------------------------------------------- filtering

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/**
 * The raw data of an image of `samples` (height rows of width x bpp samples),
 * each row behind its filter byte. `choice` is a fixed filter type (0-4), or
 * 'minsum', 'pairs' or 'brute' (per-row choice, lowest type on a tie).
 * Brute force weighs each trial by a real deflate of the row after the 32 KiB
 * written before it.
 */
function filterImage(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') {
        cost = signedSum(trial[t].subarray(1));
      } else if (choice === 'pairs') {
        cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      } else {
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- encoding

/** The PNG bytes of one form, trying filter choices and keeping the smallest. */
function encodeForm(form, width, height, allowBrute, rushed) {
  const { colourType, bpp, samples, plte, trns } = form;
  const head = [['IHDR', ihdrOf(width, height, colourType)]];
  if (plte) head.push(['PLTE', plte]);
  if (trns) head.push(['tRNS', trns]);

  // Screen every filter choice by real deflates. Level 9 is not always the
  // smallest: on some rows level 6 wins (its match search decides
  // differently), so each choice is weighed at both levels. The filtered and
  // RLE strategies are then tried on the two best streams: on flat images
  // they can win thousands of bytes over the default strategy.
  const ranked = [];
  const debug = [];
  for (const choice of form.filters) {
    if (choice === 'brute' && !allowBrute) continue;
    const raw = filterImage(samples, width, height, bpp, choice);
    const levels = rushed
      ? [{ level: 9, memLevel: 9 }]
      : [
          { level: 6, memLevel: 8 },
          { level: 9, memLevel: 9 },
        ];
    for (const opts of levels) {
      const comp = deflateSync(raw, opts);
      if (process.env.PS_DEBUG) debug.push(`${choice}@${opts.level}:${comp.length}`);
      ranked.push({ raw, comp, bytes: comp.length });
    }
  }
  ranked.sort((a, b) => a.bytes - b.bytes);
  const finalists = [];
  for (const r of ranked) {
    if (!finalists.some((f) => f.raw === r.raw)) finalists.push(r);
    if (finalists.length === 2) break;
  }
  // Seed with the best stream the screen already found; the extra strategies
  // below only replace it when they genuinely write fewer bytes.
  let bestComp = ranked[0].comp;
  let bestRaw = ranked[0].raw;
  for (const f of finalists) {
    for (const opts of [
      { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
      { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
      { level: 6, memLevel: 8, strategy: constants.Z_FILTERED },
      { level: 9, memLevel: 9, strategy: constants.Z_RLE },
    ]) {
      const comp = deflateSync(f.raw, opts);
      if (comp.length < bestComp.length) {
        bestComp = comp;
        bestRaw = f.raw;
      }
    }
  }
  const png = pngOf([...head, ['IDAT', new Uint8Array(bestComp)], ['IEND', new Uint8Array(0)]]);
  if (process.env.PS_DEBUG) console.error(`  ct${colourType} ${debug.join(' ')} -> ${png.length}`);
  return { png, raw: bestRaw };
}

/** Rebuild a PNG with a different IDAT stream (same IHDR/PLTE/tRNS/IEND). */
function swapIdat(png, stream) {
  const chunks = [];
  let at = 8;
  const view = new DataView(png.buffer, png.byteOffset, png.byteLength);
  while (at < png.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(png[at + 4], png[at + 5], png[at + 6], png[at + 7]);
    if (type !== 'IDAT') chunks.push([type, png.subarray(at + 8, at + 8 + len)]);
    at += 12 + len;
  }
  const idatAt = chunks.findIndex(([t]) => t === 'IEND');
  chunks.splice(idatAt, 0, ['IDAT', new Uint8Array(stream)]);
  return pngOf(chunks);
}

/** The forms one image can be written in, each with its filter choices. */
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum', 'brute']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else if (opaque) {
    ct = 2;
  } else if (key !== null) {
    ct = 2;
    trns = Uint8Array.of(0, key >> 16, 0, (key >> 8) & 255, 0, key & 255);
  } else {
    ct = 6;
  }
  forms.push({
    colourType: ct,
    bpp: ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

// ---------------------------------------------------------------- optimal-parse DEFLATE
//
// A small optimal-parsing DEFLATE encoder in the manner of zopfli, written
// from the DEFLATE spec (RFC 1951) and the zlib format (RFC 1950). It exists
// because zlib's greedy/lazy match search leaves 11-18% on these filtered
// screenshot streams: the shortest-path parse below weighs every literal and
// match by the block's real Huffman bit costs, iterates the cost model, and
// keeps the smallest stream. It is only ever used when it is verified: the
// stream is inflated again and compared byte for byte, and it must be smaller
// than zlib's stream for the same raw data, or zlib's stream is kept.

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/** Bits written LSB-first into bytes; Huffman codes MSB-first, as DEFLATE wants. */
class BitWriter {
  constructor() {
    this.bytes = [];
    this.bit = 0;
    this.cur = 0;
  }
  writeBits(value, count) {
    for (let i = 0; i < count; i++) {
      this.cur |= ((value >> i) & 1) << this.bit;
      this.bit++;
      if (this.bit === 8) {
        this.bytes.push(this.cur);
        this.cur = 0;
        this.bit = 0;
      }
    }
  }
  writeCode(code, len) {
    for (let i = len - 1; i >= 0; i--) this.writeBits((code >> i) & 1, 1);
  }
  finish() {
    if (this.bit > 0) this.bytes.push(this.cur);
    return new Uint8Array(this.bytes);
  }
}

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lengthCode(len) {
  for (let i = 28; i >= 0; i--) {
    if (len >= LEN_BASE[i]) return [i, LEN_EXTRA[i], len - LEN_BASE[i]];
  }
  return [0, 0, 0];
}

function distCode(d) {
  for (let i = 29; i >= 0; i--) {
    if (d >= DIST_BASE[i]) return [i, DIST_EXTRA[i], d - DIST_BASE[i]];
  }
  return [0, 0, 0];
}

/** Lookup tables so the parse loop never scans: length -> [code, extraBits]. */
const LEN_TAB = (() => {
  const t = new Array(259);
  for (let len = 3; len <= 258; len++) {
    const [c, e] = lengthCode(len);
    t[len] = [c, e];
  }
  return t;
})();
const DIST_TAB = (() => {
  const t = new Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const [c, e] = distCode(d);
    t[d] = [c, e];
  }
  return t;
})();
// Lengths worth considering for one distance, as a set for the longest check.
const BOUND_SET = new Set([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 257, 258]);

/**
 * Huffman code lengths for `freq` (counts), each at most maxBits, by the
 * zlib method: build the tree, fix any overflow past maxBits, then reassign
 * lengths by frequency order. A single symbol gets length 1.
 */
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const present = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) present.push(i);
  if (present.length === 0) return lengths;
  if (present.length === 1) {
    lengths[present[0]] = 1;
    return lengths;
  }
  // Build the Huffman tree by repeatedly combining the two smallest nodes.
  // nodes: {freq, symbol (-1 for inner), left, right}
  const nodes = present.map((s) => ({ freq: freq[s], symbol: s, left: null, right: null }));
  const depth = new Uint8Array(n);
  const count = new Array(maxBits + 2).fill(0);
  const work = nodes.slice();
  while (work.length > 1) {
    work.sort((a, b) => a.freq - b.freq || (a.symbol - b.symbol));
    const a = work.shift();
    const b = work.shift();
    work.push({ freq: a.freq + b.freq, symbol: -1, left: a, right: b });
  }
  const walk = (node, d) => {
    if (node.symbol >= 0) {
      depth[node.symbol] = d;
      return;
    }
    walk(node.left, d + 1);
    walk(node.right, d + 1);
  };
  walk(work[0], 0);
  let overflow = 0;
  for (const s of present) {
    if (depth[s] > maxBits) overflow++;
  }
  const blCount = new Array(maxBits + 1).fill(0);
  if (overflow === 0) {
    for (const s of present) blCount[depth[s]]++;
  } else {
    for (const s of present) blCount[Math.min(depth[s], maxBits)]++;
    // zlib's overflow fix: move leaves down from the deepest allowed level.
    do {
      let bits = maxBits - 1;
      while (blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    } while (overflow > 0);
  }
  // Reassign lengths by frequency order: shortest lengths to most frequent.
  const order = present.slice().sort((a, b) => freq[b] - freq[a] || a - b);
  let at = 0;
  for (let len = 1; len <= maxBits; len++) {
    for (let k = 0; k < blCount[len]; k++) lengths[order[at++]] = len;
  }
  return lengths;
}

/** Canonical Huffman codes for `lengths`. */
function huffmanCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    if (lengths[i]) codes[i] = nextCode[lengths[i]]++;
  }
  return codes;
}

/** Fixed Huffman code lengths (RFC 1951) for the first cost model. */
function fixedLengths() {
  const lit = new Uint8Array(288);
  for (let i = 0; i < 144; i++) lit[i] = 8;
  for (let i = 144; i < 256; i++) lit[i] = 9;
  for (let i = 256; i < 280; i++) lit[i] = 7;
  for (let i = 280; i < 288; i++) lit[i] = 8;
  const len = new Uint8Array(29);
  for (let i = 0; i < 29; i++) len[i] = lit[257 + i];
  const dist = new Uint8Array(30).fill(5);
  return { lit, len, dist };
}

/**
 * Shortest-path parse of `raw` under the given code lengths. Returns the LZ77
 * sequence [{lit} | {len, dist}] and its bit cost. `deadline` (ms epoch)
 * aborts the parse by throwing when the wall gets short.
 *
 * For each position the hash chains are walked most-recent-first, and `sublen`
 * records, for every length, the shortest distance achieving it: a short match
 * nearby is often cheaper than a long match far away, and only the longest
 * match's distance would miss it.
 */
function optimalParse(raw, litLen, lenLen, distLen, deadline) {
  const n = raw.length;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const choiceLen = new Int16Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  cost[0] = 0;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (i) => ((raw[i] << 10) ^ (raw[i + 1] << 5) ^ raw[i + 2]) & 32767;
  const sublen = new Uint16Array(259);
  let prevBest = 0; // longest match found at the previous position
  // Lengths worth considering for one distance: the largest length in each
  // length code's range, plus the longest match itself.
  const BOUND = [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 257, 258];
  for (let i = 0; i < n; i++) {
    if ((i & 8191) === 0 && Date.now() > deadline) throw new Error('optimal parse ran out of wall');
    const ci = cost[i];
    // Literal.
    const lc = ci + litLen[raw[i]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      choiceLen[i + 1] = 0;
    }
    // Matches at i through the hash chains, nearest first.
    if (i + 3 <= n) {
      const h = hashAt(i);
      const limit = i > 32768 ? i - 32768 : 0;
      let j = head[h];
      let bestLen = 0;
      let chain = 0;
      const maxL = Math.min(258, n - i);
      // Only entries up to the previous position's longest match can be set.
      sublen.fill(0, 0, prevBest + 1);
      while (j >= limit && chain++ < 256) {
        // A link that cannot beat the best length so far adds nothing: its
        // lengths are already recorded at a nearer distance.
        if (bestLen > 0 && raw[j + bestLen] !== raw[i + bestLen]) {
          j = prev[j];
          continue;
        }
        let len = 0;
        while (len < maxL && raw[j + len] === raw[i + len]) len++;
        if (len > bestLen) {
          const d = i - j;
          for (let l = bestLen + 1; l <= len; l++) sublen[l] = d;
          bestLen = len;
          if (len === maxL) break;
        }
        j = prev[j];
      }
      prevBest = bestLen;
      if (bestLen >= 3) {
        for (let bi = 0; bi < BOUND.length; bi++) {
          const L = BOUND[bi];
          if (L > bestLen) break;
          const d = sublen[L];
          const lct = LEN_TAB[L];
          const dct = DIST_TAB[d];
          const c = ci + lenLen[lct[0]] + lct[1] + distLen[dct[0]] + dct[1];
          if (c < cost[i + L]) {
            cost[i + L] = c;
            choiceLen[i + L] = L;
            choiceDist[i + L] = d;
          }
        }
        if (!BOUND_SET.has(bestLen)) {
          const d = sublen[bestLen];
          const lct = LEN_TAB[bestLen];
          const dct = DIST_TAB[d];
          const c = ci + lenLen[lct[0]] + lct[1] + distLen[dct[0]] + dct[1];
          if (c < cost[i + bestLen]) {
            cost[i + bestLen] = c;
            choiceLen[i + bestLen] = bestLen;
            choiceDist[i + bestLen] = d;
          }
        }
      }
    }
    // Insert position i into the chains for later positions.
    if (i + 2 < n) {
      const h = hashAt(i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Backtrack into the LZ77 sequence.
  const seq = [];
  let i = n;
  while (i > 0) {
    const L = choiceLen[i];
    if (L === 0) {
      seq.push({ lit: raw[i - 1] });
      i--;
    } else {
      seq.push({ len: L, dist: choiceDist[i] });
      i -= L;
    }
  }
  seq.reverse();
  return { seq, bits: cost[n] };
}

/** Frequencies of the LZ77 sequence, for the Huffman lengths. */
function sequenceFreqs(seq) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  for (const s of seq) {
    if (s.lit !== undefined) {
      litFreq[s.lit]++;
    } else {
      litFreq[257 + lengthCode(s.len)[0]]++;
      distFreq[distCode(s.dist)[0]]++;
    }
  }
  litFreq[256]++; // end of block
  if (!distFreq.some((f) => f > 0)) distFreq[0] = 1; // one distance code minimum
  return { litFreq, distFreq };
}

/** The code-length code's RLE tokens for the lit/len + distance lengths. */
function clTokens(lengths) {
  const tokens = [];
  let i = 0;
  while (i < lengths.length) {
    const v = lengths[i];
    if (v === 0) {
      let run = 0;
      while (i + run < lengths.length && lengths[i + run] === 0) run++;
      while (run >= 11) {
        const take = Math.min(run, 138);
        tokens.push({ sym: 18, extra: take - 11 });
        i += take;
        run -= take;
      }
      if (run >= 3) {
        tokens.push({ sym: 17, extra: run - 3 });
        i += run;
        run = 0;
      }
      while (run > 0) {
        tokens.push({ sym: 0 });
        i++;
        run--;
      }
    } else {
      tokens.push({ sym: v });
      i++;
      let run = 0;
      while (i + run < lengths.length && lengths[i + run] === v) run++;
      while (run >= 3) {
        const take = Math.min(run, 6);
        tokens.push({ sym: 16, extra: take - 3 });
        i += take;
        run -= take;
      }
    }
  }
  return tokens;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** Encode one LZ77 sequence as a single dynamic-Huffman DEFLATE block. */
function encodeDynamicBlock(seq, litLen, distLen) {
  // Trim trailing zero lengths (at least 257 lit/len codes, 1 distance code).
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i]) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLen[i]) { hdist = i + 1; break; }
  const allLens = [...litLen.slice(0, hlit), ...distLen.slice(0, hdist)];
  const tokens = clTokens(allLens);
  const clFreq = new Array(19).fill(0);
  for (const t of tokens) clFreq[t.sym]++;
  const clLen = huffmanLengths(clFreq, 7);
  const clCode = huffmanCodes(clLen);
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]]) { hclen = i + 1; break; }
  const litCode = huffmanCodes(litLen);
  const distCodeArr = huffmanCodes(distLen);
  const w = new BitWriter();
  w.writeBits(1, 1); // BFINAL
  w.writeBits(2, 2); // BTYPE dynamic
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLen[CL_ORDER[k]], 3);
  for (const t of tokens) {
    w.writeCode(clCode[t.sym], clLen[t.sym]);
    if (t.sym === 16) w.writeBits(t.extra, 2);
    else if (t.sym === 17) w.writeBits(t.extra, 3);
    else if (t.sym === 18) w.writeBits(t.extra, 7);
  }
  for (const s of seq) {
    if (s.lit !== undefined) {
      w.writeCode(litCode[s.lit], litLen[s.lit]);
    } else {
      const [lc, le, lv] = lengthCode(s.len);
      w.writeCode(litCode[257 + lc], litLen[257 + lc]);
      w.writeBits(lv, le);
      const [dc, de, dv] = distCode(s.dist);
      w.writeCode(distCodeArr[dc], distLen[dc]);
      w.writeBits(dv, de);
    }
  }
  w.writeCode(litCode[256], litLen[256]); // end of block
  return w.finish();
}

/**
 * The optimal-parse zlib stream of `raw`, or null when it is not worth it.
 * Iterates the cost model `rounds` times from the fixed Huffman lengths (one
 * round already beats zlib on these streams; the second refines it). The
 * stream is verified by re-inflation before it is returned; anything wrong
 * falls back to null and the caller keeps zlib's stream.
 */
function optimalDeflate(raw, deadline, rounds = 2) {
  try {
    const fixed = fixedLengths();
    let best = null;
    let model = fixed;
    for (let round = 0; round < rounds; round++) {
      const { seq } = optimalParse(raw, model.lit, model.len, model.dist, deadline);
      const { litFreq, distFreq } = sequenceFreqs(seq);
      const litLen = huffmanLengths(litFreq, 15);
      const distLen = huffmanLengths(distFreq, 15);
      const block = encodeDynamicBlock(seq, litLen, distLen);
      if (best === null || block.length < best.length) best = block;
      model = { lit: litLen, len: (() => { const l = new Uint8Array(29); for (let i = 0; i < 29; i++) l[i] = litLen[257 + i]; return l; })(), dist: distLen };
    }
    if (best === null) return null;
    // Wrap as a zlib stream and verify it inflates back to the raw bytes.
    const out = new Uint8Array(2 + best.length + 4);
    out[0] = 0x78;
    out[1] = 0xda;
    out.set(best, 2);
    new DataView(out.buffer).setUint32(2 + best.length, adler32(raw));
    const back = inflateSync(out);
    if (back.length !== raw.length) return null;
    for (let i = 0; i < raw.length; i++) if (back[i] !== raw[i]) return null;
    return out;
  } catch {
    return null;
  }
}

// ---------------------------------------------------------------- main

const ids = readdirSync(I).sort();
for (const id of ids) {
  const t0 = Date.now();
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const forms = formsOf(rgba);
  // Time guards: brute force only while the wall still has room for the rest,
  // and a single level-9 screen when the wall is getting short.
  const remaining = ids.length - ids.indexOf(id);
  const allowBrute = elapsed() + remaining * 2500 < WALL_MS;
  const rushed = elapsed() > 35000;
  let best = null;
  let bestName = '';
  let bestRaw = null;
  for (const form of forms) {
    const { png, raw } = encodeForm(form, width, height, allowBrute, rushed);
    const name = `ct${form.colourType}`;
    if (best === null || png.length < best.length) {
      best = png;
      bestName = name;
      bestRaw = raw;
    }
  }
  // Optimal-parse deflate, once per image on the winning form's stream only:
  // verified by re-inflation inside, and only kept when it is smaller than
  // zlib's. The parse is O(n) with a hash-chain search, so big streams get
  // one round and only while the wall is still young, small ones get two;
  // the whole step is capped by an absolute deadline (never past START+44 s)
  // so the 60 s wall is never threatened.
  if (bestRaw !== null && elapsed() < 45000) {
    const small = bestRaw.length <= 1000000;
    if (small || elapsed() < 10000) {
      const rounds = small ? 2 : 1;
      const dl = Math.min(Date.now() + 7000, START + WALL_MS - 8000);
      if (Date.now() < dl - 1000) {
        const custom = optimalDeflate(bestRaw, dl, rounds);
        if (process.env.PS_DEBUG) console.error(`  optimal: ${custom === null ? 'null' : custom.length} vs zlib ${best.length}`);
        if (custom !== null) {
          const swapped = swapIdat(best, custom);
          if (swapped.length < best.length) best = swapped;
        }
      }
    }
  }
  // Write the answer: create the output directory, never delete /output itself.
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), best);
  console.error(`${id}: ${bestName} ${best.length} bytes in ${Date.now() - t0} ms (wall ${elapsed()} ms)`);
}
