# Full negative layers: remove the aspect ratio restriction

**M, Lean.** In the official strict domain, for *every* K≥16 with
16K≤a, write E=ab−r and L=a+b−2. All conclusions are GridSpan at the
official critical rank and with the original grid size.

* horizon_grid36: if L≤2K², E+B=K(L+1−K), 192B≤b, the span holds.
  No b/a restriction, lower bound on c, congruence, or slack condition.
* whole_layer36: in particular if 192·max(0,L−K(K−1))≤b, every c
  with (K−1)L<E<K(L+1−K) is covered. This is the entire open negative
  interval for the label count K−1, not just an endpoint.
* horizon36 and horizon_area36 derive c≥7L and 3ab≤4K⁴ respectively.
  If the contact rank M has K+M≤b, a single genuine word has b<48M
  by the degree-four test. Its 4B+1 contact slots pay for the actual
  omitted-label flag, using the one-sided batch bound KM≤H+B.
  Otherwise 32w≤17L, so the two-polar clip against the second flag
  (thickness M−K) gives the required contradiction directly.

**O.** Other width regimes and larger offsets below K(L+1−K) are
not inferred. This is neither the full largeFirst field nor a final
unconditional H3 theorem; it is an unconditional Lean result on the
displayed domain within the prior paper coverage.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
