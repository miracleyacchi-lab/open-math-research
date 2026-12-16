# Rectangular H3: long-axis pencil region

The terminal theorem `RectangularH3.FortyEight.pencil_grid39` proves the actual bounded-grid witness at the critical rank under
`K ≥ 17`, `(K−1)L < E`, `E+B=K(L+1−K)`, `3L² ≤ (c−L)K²`, and `20BL ≤ aK²`, for strict H3 parameters.
The balanced specialization uses `K ≥ 24`, `b ≤ 2a`, `60B ≤ K²`, and the same layer hypotheses, without the separate slope test.
Here `L=a+b−2` and `E=ab−R`. No general H3 closure is asserted.

## Verification and replay

The terminal compiled with Lean 4.33.1 (warnings as errors), then passed a separate `leanchecker -v PencilGrid39` replay against built imports.
The four exported theorems show only `propext`, `Classical.choice`, and `Quot.sound`.
This is not a fresh transitive rebuild or a Left to Solve checker result.
The historical dependency inventory and logs are in the two subdirectories. `Sources` contains the terminal's local source closure from the recorded hashes.
To reproduce, use Lean 4.33.1 and a built mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474` on LEAN_PATH, then run from this directory:
```sh
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/Sources${LEAN_PATH:+:$LEAN_PATH}"
cd Sources
while IFS= read -r m; do
  lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
done < ../BUILD_ORDER
leanchecker -v PencilGrid39
```
The ordered source closure was extracted for this archive; the attached logs are the original terminal checks, not a new run of the entire build recipe.
