# All negative offsets in a balanced band

`balanced_grid40` proves the true official grid endpoint, unconditionally under the explicit numerical band: strict H3, b≤2a, 800≤q, 1000q≤a, qL≤E≤f(q+1). The endpoints are included. `tall_layers40` needs no independent condition on a for q≥3000. This is not the full unrestricted H3 theorem. No supplied rank or generic-position certificate, label selector, kernel word, or field-computation oracle appears among these hypotheses.

`mixed_impossible40` combines the simultaneous canonical-record upper bound at every label with projection controls and the aggregate Hessian charge. A good label is selected only after generic opens have been intersected. The scalar gates are discharged by the actual maximal word, pencil and polar for the balanced band above.

## What this checks

The local source closure has 220 project modules; 204 are referenced byte-for-byte at Git commit `98bcf2e624747418074a81e8ec6bb9d6e604ff41`, and 16 new Lean sources and their original logs are included here. All 16 new modules passed the compiler (warnings as errors) and individual `leanchecker -v` runs against built imports. Printed axiom lists are subsets of propext, Classical.choice, Quot.sound. This is not a fresh kernel replay of all upstream dependencies, an external checker result, or a complete proof of the unrestricted target.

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
