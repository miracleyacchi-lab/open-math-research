# Two further arithmetic exits for the charged flag

The near-saturation exit pays an owner deficiency B out of a lower
bound n on the local plane dimension via B(c−L)≤n·g, where
g≤K(c−L)+E−r−L. A surviving local rank must then have M+K>b;
the clipped-star contradiction in this packet only needs L≤2K² and
KL≤E+2K² at sufficiently small residual width. This permits a genuine
positive owner loss (including some canonical negative budgets).

The double-drop exit instead uses D≤s(w+1−s), 2s≤w+1, s≤K.
At K²≥80L it still forces a contradiction for 11w≤7L. The
double-drop geometric implication is not assumed proved here.
These are arithmetic lemmas only, not independent grid terminals.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
