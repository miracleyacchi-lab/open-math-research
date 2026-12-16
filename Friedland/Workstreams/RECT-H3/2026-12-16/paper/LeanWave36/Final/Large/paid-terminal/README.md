# A genuine grid theorem below the next saturation threshold

Let L=a+b−2, r=expected, E=ab−r, f(K)=K(L+1−K). All results
use the same strict triple and actual-Jacobian machinery.
**near_clean35** requires only the following numerical conditions
in addition to strictness:

    K≥8, 16K≤a, a²≤K³, 32a≤b, 9L≤c, L≤2K²,
    0≤B=f(K)−E, 128B≤K.

Then GridSpan holds at r. A more general gate **paid_grid35**
allows a cubic quota q and two nonnegative payment parameters
g,n subject to explicit inequalities in the source. The selected
owner batch on K labels gives KM≤H+B, *not* KM≤H. The positive
deficiency is absorbed by B(c−L)≤ng, g≤K(c−L)+E−r−L and the
independently proved bound n≤M. This rules out M+K≤b. At large
M the full flag with d=M−K conflicts with the K-clipped or
triangular charge.

**negative_family35** includes the separate proof of the parameter
conditions for each integer K≥16384 and

    a=128K, b=2K²−128K+2, c=254K²−16256K−7999.

Here (K−1)L < E < f(K), so the owner loss is positive and the
canonical layer is a genuinely negative one of unbounded index.
This is not merely an equality layer or a numerical experiment.
Full rectangular H3 outside the proven domains is not asserted.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
