# General even W: improved high-gap coordinate-child capacity and large-g eligible-child reduction

This addendum strengthens the direct H-coordinate mixed base theorem, without claiming any new three-factor true floor. Use the already proved/independently audited general even-W marker/perfect transfers and one-surplus axial/corner/partition theorem. W=C^{d0} tensor H, H product of other small factors dim P>=2, total dim W=M=d0 P=2q even, w0=d0-1, w_H=sum H projective dimensions, w=w0+w_H. Fix delta>=w, g=delta-w+1>=1. We want the stable lower mixed base r=qn+1, alpha=m-1, beta=0, b=n+delta, m=ceil(qg/2)-1. All uses of three-factor true floor below are explicit hypotheses at THIS selected d0 and THIS same delta; no inference from a diagonal or unrelated gap theorem.

## 1. Exact aggregate slice alpha capacity

Assume the three-factor (d0,n,n+delta) has true critical lower independent for all sufficiently large n. Put v=d0 n/2, D0=2n+delta+d0-2, h0=d0(g+w_H)/4. Its exact ratio is v+h0-h0*(delta+d0-2)/D0. Since v+h0 is a quarter-integer and this positive correction tends to zero, for sufficiently large n its true floor is
 L3=ceil(v+h0)-1.
Split H into its P coordinate words. Distribute r=Pv+1 full points evenly with counts r_i=floor(r/P) or ceil(r/P), write Delta_i=r_i-v<=1 (and |Delta_i|<=1). Each slice gets its r_i true full 3-factor tangents, its assigned alpha_i A-fibers, and one pure radial 3-factor label for each full point at an adjacent H word, EXACTLY as the earlier direct H-coordinate proof.

Instead of requiring each alpha_i close to uniform, choose them according to actual child rank capacity
 0<=alpha_i<=L3-r_i.
For large g below L3>=r_i, so capacities nonnegative. Their total is
 P L3-r=P ceil(v+h0)-P-Pv-1
 >= ceil(P h0)-P-1,
using Pv integer and P ceil x>=ceil(Px).
Meanwhile parent alpha=ceil(P d0 g/4)-2. Thus sufficient overall capacity is
 P d0 w_H/4 >= P-1,
because ceil(x+y)-ceil(x)>=floor y>=P-1 then. This includes the small W=(2,3) case when choose d0=3,P=2,w_H=1, giving 1.5>=1. More simply d0 w_H>=4 suffices. Choose nonnegative integer alpha_i summing alpha within these capacities.

For each slice take r_i+alpha_i true independent 3-factor tangents (<=L3), replace alpha_i of the extra full blocks by their actual A-direction fibers. This gives independent mixed child columns. The remaining neighboring radial lines fit for all sufficiently large n under
 g > w_H + 4/d0.
Indeed the exact remaining room after adding them is
 (d0 g/2-alpha_i)n-Delta_i D0-sum_{u adjacent i}Delta_u.
Since alpha_i<=L3-r_i<=h0-Delta_i, its linear coefficient is at least d0(g-w_H)/4-Delta_i >= d0(g-w_H)/4-1 >0. The constants depend only on the fixed format/gap. Also this large g makes L3>=r_i automatic eventually (h0 large). All radials can hence be added independently by pure spanning; each actual child rank condition is nonempty open in whole parent point tuples and all meet. Hence this supplies the high-gap mixed LOWER base r=qn+1,alpha=m-1 for all sufficiently large n, without any single-factor perfect/mixed assumption. Then the established axial and A-splitting theorem gives the true critical pure lower at every sufficiently large width.

Note the new capacity is exact aggregate floor arithmetic, not an assumed equal-alpha assignment. It is stronger than the earlier coarse d0 w_H>=12 and d0 g>=16, especially when H small, but only uses the same selected 3-factor true lower. It does NOT establish that true 3-factor theorem.

## 2. Application to q-odd high upper remainder

For an even W with q odd and integer h=qg/2 (so g even), direct multi-surplus upper partition with S<=floor(q/2) gives all rounding classes provided ceil(g/(q-1))<=2w-1 (its block-count arithmetic). If this fails, g>(q-1)(2w-1), hence delta=w+g-1 is very large relative the fixed small dimensions.

If W has >=3 small factors, it then has exactly one even factor (2 mod4) and at least two odd factors. Remove one odd factor of dimension d. The child W' still has even product and q'=q/d odd, and at least two small factors. Choose a remaining odd factor d0>=3 for the above coordinate supply, H' its other factors. The child's gap is g'=g+d-1, much larger still, so the large-g inequality g'>w_H'+4/d0 holds. The aggregate alpha capacity also holds: if d0w_H'>=4 immediate; the possible d0=3,w_H'=1 (W'=(3,2)) gives P=2 and 1.5>=1 as checked. Thus the child high-gap lower true rank at every sufficiently large a follows IF the selected genuine three-factor floor (d0,a,a+delta) is established at that same fixed delta. This is why the relevant d0=3,5 or >=7 large-gap scopes must be checked, not imported from an unrelated equality theorem. In particular the long-third theorem in the >=7 range can be consumed only in its actual audited parameter region (delta>=d0+24, n sufficiently large); the above enormous g ensures its arithmetic but does not itself prove the theorem for d0=3 or5.

The parent upper r=qa+h is divisible by d (q'g even, since g even). Split that odd factor into singleton coordinate lines, each with t=r/d=q'a+q'g/2 full child points. The child's true lower critical is eventually q'a+q'(g+d-1)/2-1, at least t (difference q'(d-1)/2-1>=0). Hence t independent. Each slice receives additional (d-1)t opposite pure child radials, enough to fill by the exact parent superabundance count scaled by d; all simultaneous actual opens meet. This removes the original remainder in these exact eligible-child scopes.

If parent has exactly TWO small factors, one even d_e and one odd, singleton split the odd factor directly leaves the three-factor (d_e,a,a+delta) child. If its true floor is established at this same delta and >=t by the same stable arithmetic, upper follows. The d_e=2 child is the classical matrix-unbalanced obstruction, not handled by this implication. No claim for that case unless another genuine mixed/upper proof supplies it.

## Scope

The improved aggregate capacity is an unconditional reduction under one known 3-factor floor; its exact selected dimension and gap matter. It provides a broad route to the remaining q-odd residue cases when the true three-factor dependency is available. Does not solve the unbalanced single-binary child, or absent a=3/5/other fixed-long-gap true floor. The multi-surplus direct upper theorem remains an independent alternative where its block count fits.
