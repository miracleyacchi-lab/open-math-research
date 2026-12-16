# The word flag on the actual marks

Theorem **strict_flag34**. On a strict triple let a genuine maximal
symmetric word have the word-window ranks H,M. Set w=L−M, D=E−H.
Choose any K≤a with E≤K(L+1−K). If d satisfies for every p<K

    d ≤ min(M,b−p)  or  d+p ≤ M+1,

then the genuine affine Jacobian forces

    cH+d(D−w) < rM+Hw.

The same word can be evaluated on one nonempty open satisfying the
common, local, erasure, saturation, cross, and selected-owner conditions.
Local sections account for full tangent intersections, not just the
chosen word. The flag thickness is proved at each proper prefix by
taking the sum P of these intersections. The preimage estimate gives
one alternative; the other follows by bounding the image of the chosen
p tangents modulo P by p·w. No assumption of independent intersections
or independent quotients is used. The omission needed for a flag step
follows from the actual genuine Jacobian equation. Separately,
local_lower34 gives pM≤H when p≤a, p+M≤b, p(L+1−p)≤E.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
