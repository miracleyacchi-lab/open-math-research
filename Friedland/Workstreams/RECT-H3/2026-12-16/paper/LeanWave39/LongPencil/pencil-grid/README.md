# Full grid result from the pencil contact floor

M: Strict H3, K≥17, (K−1)L<E=f(K)−B, 3L²≤(c−L)K²,
20BL≤aK² suffice for an actual integral-grid spanning witness.
In particular every K≥24, b≤2a and 60B≤K² works throughout
the indicated layer without any additional c or scale test.
No claim for larger B outside these tests is made here.

# General first-excess floor

M: Strict H3 with c≥3L and E≥L. On genuine no-span data
satisfying the sharp-window bounds, a(E−L)<12EM. This also
handles arbitrarily small positive E−L, and is not a claim
of unconditional spanning on all first-layer parameters.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
