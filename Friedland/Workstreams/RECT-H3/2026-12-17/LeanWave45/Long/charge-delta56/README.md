# Corrected charge on the common tangent lift

**M.** Under strict long H3 failure the actual common chart of the maximal word admits H,M,w,g with M>0, g>0, H+w+g=E, M+w=L, and σ+cH+Mw<rM+Hw. The chart is given on one common open and contains all actual radials. Neither zero common intersections nor an extra transversality assumption is postulated.

**O.** This is an implication from genuine failure. To conclude full rank a contradictory estimate for this chart is still required.

# Shared-tail arithmetic

**M.** Produces integer batch sizes n,h subject to 2n+1≤a and nh+(h+2)d≤b, where f=E−L≥4, d=E−b, 10f≤3L, a≥44, b≥44a. Derives the precise corrected width and height bounds and proves they contradict kMg≤H(g+w) for those batch sizes.

**O.** An arithmetic implication. No assumption about the motion cost is counted as verified by this file.

## What this checks

The local source closure has 195 project modules; 190 are referenced byte-for-byte at Git commit `4a2cf985ce59426c5be95e148b25e22ade475eb6`, and 5 new Lean sources and their original logs are included here. All 5 new modules passed the compiler (warnings as errors) and individual `leanchecker -v` runs against built imports. Printed axiom lists are subsets of propext, Classical.choice, Quot.sound. This is not a fresh kernel replay of all upstream dependencies, an external checker result, or a complete proof of the unrestricted target.

## Reproduction

With Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies already on LEAN_PATH, run from this directory. The repository passed to restore.py must contain the base commit, not merely a shallow checkout of a newer one.

```sh
set -e
sha256sum -c SHA256SUMS
python3 restore.py /path/to/open-math-research build
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/build${LEAN_PATH:+:$LEAN_PATH}"
cd build
sha256sum -c ../INPUT_SHA256
while IFS= read -r m; do
  lean -j1 -M3600 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean"
done < ../ORDER
while IFS= read -r m; do leanchecker -v "$m"; done < ../DELTA_ORDER
```

The reconstruction tool verifies each source SHA256 and Git blob before writing it. The local binary hashes document the original output and are not a portability guarantee.
