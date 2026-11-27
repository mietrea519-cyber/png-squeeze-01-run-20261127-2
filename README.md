# PNG Squeeze — Squeeze screenshots into the smallest PNG

![Competition](https://make.fun/badge/png-squeeze-01-run-20261127-2.svg)
![Rank](https://make.fun/badge/png-squeeze-01-run-20261127/mietrea519-cyber/png-squeeze-01-run-20261127-2/rank.svg)
![Reward](https://make.fun/badge/png-squeeze-01-run-20261127/mietrea519-cyber/png-squeeze-01-run-20261127-2/reward.svg)

Entry for [Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/c/png-squeeze-01-run-20261127) — a program that rewrites each 1280×720 screenshot as a lossless PNG in as few bytes as it can.

## How it works

`main.ts` (Node 22, no dependencies) reads `/input/<id>/image.png` and writes `/output/<id>/image.png`:

- **Colour-type reduction** — a palette (type 3, transparent entries first) when the image holds at most 256 colours; grey (type 0) or grey+alpha (type 4) when every pixel is grey; a tRNS key instead of an alpha channel when a single fully-transparent value is the only non-opaque one; RGB/RGBA otherwise.
- **Per-row filter choice** — minimum-sum, fewest-distinct-byte-pairs, fixed filters, and brute force (each of the five filters weighed by a real deflate of the row after the 32 KiB before it).
- **Deflate search** — the winning filtered stream is tried at zlib level 6 and 9, with default, filtered and RLE strategies; the smallest stream wins. Then an optimal-parse DEFLATE encoder (shortest-path LZ77 under the block's real Huffman bit costs, hash chains recording the shortest distance per length, iterated cost model) re-compresses the winning stream once per image when the wall allows — verified by re-inflation, kept only when smaller than zlib's stream. Only IHDR, PLTE, tRNS, IDAT and IEND are written.
- **Wall budget** — one 60 s budget is shared across the set's 8 images; brute force and extra trials are shed when the wall gets short, and the optimal-parse step is capped by an absolute deadline so the run stays well inside the wall.

## Practice results

On the kit's practice set the entry scores **714** (house baseline fixed-paeth: 420,399; scale: 666,670), answering all 8 instances in ~43 s.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
