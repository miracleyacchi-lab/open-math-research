# Even W: multi-surplus simultaneous corner transfer and dense-product mixed n=2 bases

This extends the independently audited multi-surplus axial theorem (AOP-Certificate-General-Even-W-MultiSurplus-Rado-Axial-Uniform.md) with a genuine simultaneous corner shift; the new corner theorem should itself be independently audited. It then supplies dense-product mixed bases for the no-eligible-child high-gap upper partition without a three-factor source. Let W be an even product of >=2 small factors, M=2q, w=sum(d_i-1). All points and fibers actual. No odd-product extrapolation.

## 1. Multi-surplus simultaneous corner

In a mixed state r full, alpha A-fibers, beta B-fibers, assume r+beta=qn+s, 1<=s<=floor(q/2). Suppose old state at (n,b) independent with codim rho>=s, and b>=w-1, r+alpha<=q(b-w+1). Enlarge A,B by one and add q full corner points, holding alpha,beta fixed. Then actual mixed independence is preserved.

Use the unconditional exact perfect W x C^w q-point seed and its genuine moment map K0 -> Q tensor C^(w-1) proved in General-Even-W-Marker-Perfect-Transfer.md. The q actual W corner labels are parameters ranging independently over their pure-factor space, not restricted to the special graph frame of the axial theorem.

At zero embed all old full/partial labels inside old axes, extend old full derivative directions and A/B fibers toward new coordinates, and place q corner points w_i tensor a_* tensor b_*. Old interior independent. New-A edge receives U tensor B from corner B-old derivatives (U span of q corner W labels), and the r+alpha old W,B radial marks. By the capacity bound, one can assign these r+alpha projected actual marks as basis marks on nonreserved B coordinates leaving w-1 whole coordinates unused (q projected pure W basis per filled coordinate, arbitrary leftovers). Fix a corner perfect moment tuple for the W labels. This coordinate assignment is possible for its Q=W/U because projected pure W vectors span. Thus projected old marks independent, and choose eta_i movements of the corner B labels into the reserved w-1 coordinates with exact moment values. K0 of dimension q(w-1) maps injectively to this new-A quotient, a nonempty actual rank-open in all old labels, corner labels and eta.

New-B edge receives M_old W,A marks of size r+beta=qn+s from old full derivatives and B-fibers, and q A_old-fibers with corner W,b_* labels (which are allowed to move b_*+epsilon eta_i). It is exactly the new slice of the audited multi-surplus axial theorem, with balanced graph+extra marker condition showing full slice and exactly s zero-order relations. Since rho>=s, that theorem's actual generic marker+Rado argument supplies a nonempty open where these s relation first derivatives, under the same type of movements eta_i, are independent in the old interior quotient. This nonempty open ranges over all actual q W corner labels (the graph-frame configurations used for proof of nonemptiness are actual points of this parameter space).

Now all relevant conditions (old independent, projected edge ranks, W corner full, K0 injection, s old-B-edge relation repair) are nonempty opens in the SAME irreducible parameter product of actual old full/fiber marks, actual corner W labels and eta_i. Their intersection is nonempty. At zero the only dependencies are K0 and those s new-B relations: all old interior and all new-A columns independent, corner full with exact K0. The first-order images of K0 go into NEW-A quotient, while the s B-edge kernel images go into OLD interior quotient via the corner old-A derivatives' B movement. These two blocks are separate, so whole kernel map injective. Dividing corresponding kernel-column combinations by epsilon proves actual mixed independence.

This supplies a true multi-surplus corner transfer, not just numerical capacity. It does not assert full-spanning transfer if rho<s; that case is unnecessary for the dense base induction below.

## 2. Dense product n=2 actual mixed seed

Let delta>=w, g=delta-w+1, C=delta+w-1=2w+g-2 and h=qg/2 INTEGER. Assume dense condition
 q >= w²+3w+3=(w+1)(w+2)+1.
For desired surplus s<=floor(q/2), choose alpha=h-s,beta0,r=qn+s at n=2,b=delta+2=w+g+1. Suppose
 2h >= s(C+3), and ceil(s/2)(C+2)<h.
These exact arithmetic conditions ensure the n2 mixed state has an actual independent witness and codim >=s (positive).

Split the dimension-two A axis into two coordinate singleton lines. Put t0=q+floor(s/2) full W x B points in one slice and t1=q+ceil(s/2) in the other; total 2q+s. All alpha A-directed fibers are common W,B pure radial labels in BOTH slices.

First show the pure child rank t1 independent in W x B. Split its B axis into b=w+g+1 singleton coordinate lines and distribute t1 actual W points evenly. Max W full count u=ceil(t1/b). For each such line, actual own u_i W tangents plus t1-u_i other radials fit if t1+w u<=2q. The cited invariant secant primary theorem (Blomenhofer-Casarotti, Cor3.5/Thm4.8, https://ir.cwi.nl/pub/34766/34766.pdf#page=6) supplies true W tangent independence if u<=2q/(w+1)-(w+1). Check both:
 k=ceil(s/2)<h/(C+2)=qg/[2(2w+g)], so t1=q+k<q+qg/[2(2w+g)].
 Thus t1/b<=q/(w+1), since 1+g/(2(2w+g)) <= (w+g+1)/(w+1). Then u<=q/(w+1)+1<=2q/(w+1)-(w+1) by dense q.
 For the column bound, using u<=t1/b+1, enough t1<=(2q-w)b/(b+w). Subtracting q and multiplying b+w shows the required inequality from
 q(g+1)-w(w+g+1) - qg(2w+g+1)/[2(2w+g)] >=0.
 This is >=q(g+1)/2 - w(w+g+1), positive at g>=1 because q>=w²+3w+3>w(w+2), and the coefficient q/2-w positive. Thus the exact actual B slices all fit.
Each child slice rank-open in actual point tuple nonempty by own true independent W tangents and generic extra pure radials; simultaneous intersection gives pure t1 independence, hence t0 by deletion.

Return to binary A slices: own t_i independent true W,B tangents and opposite t_j radial lines and alpha COMMON radial lines. The worst column excess is governed exactly by room
 [2h-s(C+2)-(s mod 2)(C+2)]/2 = h-ceil(s/2)(C+2)>0.
Indeed D_Y=w+b=C+3, so difference in two slice column counts is (t1-t0)(D_Y-1); total mixed codim in ambient n2 is 2h-s(C+2). Own t_i true independence plus generic actual pure radial extension proves each slice independent. Both slice opens meet in the SAME two point groups and common radial labels (common labels need not be chosen separately). Thus actual mixed n2 state independent. Its codim 2h-s(C+2)>=s by first inequality. Corner capacity at all n is r+alpha=qn+h<=q(b-w+1)=qn+2h. Under simultaneous multi-surplus corner, n,b grow by one and old independent codim (h-s)n-s C increases since s<h. Therefore this one n2 seed supplies ALL n>=2 for every allowed s.

## 3. Choose capacities to close every dense q-even integer-h upper remainder

Assume q even (M divisible by4), integer h=qg/2. Under the dense bound feasible products have w>=8: for d_i>=2, dim W<=2^w, so q<=2^(w-1); for w=2,...,7 these do not reach w²+3w+3. Thus B=q/2>4w+1, and the following gives a uniform partition bound S.

If g>=2w+1, set S=B=q/2. Any s<=S meets 2h>=s(C+3) since qg>= (q/2)(g+2w+1). Even s meet ceil(s/2)(C+2)<h immediately from this strict room; for largest possible odd s<=B, it suffices (B+1)(g+2w)<2B g, equivalently (B-1)g>2w(B+1), true already at g=2w+1 because B>4w+1. Thus all s<=S allowed. Partition h into ceil(h/S)=g blocks, <=C+1.

If 1<=g<=2w, take S=2 floor(h/(C+3)), even. Here x=h/(C+3)=qg/[2(g+2w+1)] >=q/[4(w+1)] >= (w+2)/4 >2, so S>=4. Also S<=2h/(C+3)<q/2=B by g<=2w. All s<=S meet 2h>=s(C+3), and ceil(s/2)(C+2)<=S(C+2)/2<h. Partition h into k=ceil(h/S) blocks. Since x>2, x/floor x<3/2 so h/S<3(C+3)/4 <=C+1 (C>=15). Hence k<=C+1.

In both cases use the dense n2 mixed bases for every chosen s_i<=S, propagate by the new multi-surplus corner theorem, and use the independently proved multi-surplus axial theorem and exact A-block capacity rounding from MultiSurplus-Upper-Remainder-Conditional.md. The latter applies because k<=C+1, giving n_i<=floor(s_i(a+C)/h) summing a for all sufficiently large a, exact outside A-fiber counts, and each local final room<=0. Thus true critical upper holds at all sufficiently large widths, with no eligible-child assumption.

The general dense base one-surplus lower (BC n1 theorem) already gives the true lower for all high gaps. Therefore, SUBJECT to independent audit of this new simultaneous corner, every EVEN product W with q even and dense q bound has both critical ranks/all ranks for every sufficiently large a and every fixed high gap delta>=w, all residues. This proof requires no three-factor long-gap theorem and no fixed-minimum search. For q odd, the high g block-count arithmetic can still fail when using floor(q/2); do not infer its remaining residues from this q-even conclusion. For even W low gaps the earlier general perfect/dual mechanism already supplies eventual all ranks under dense bound. No odd-product or global-AOP claim.
