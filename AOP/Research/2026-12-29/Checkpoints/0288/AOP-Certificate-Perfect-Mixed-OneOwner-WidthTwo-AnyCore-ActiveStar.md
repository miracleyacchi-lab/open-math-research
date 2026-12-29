# One owner, one width two: arbitrary-core perfect mixed theorem via active star and slot pairing

This extends the exact one-owner active-star seed to A dimension 2 and arbitrary B dimension m, for every physical Segre core W with C=w−1≥1. It is not a whole AOP theorem. Use the genuine mixed state with one own full point, external B-fibers P−1, external A-fibers Q−1, inclusive counts P,Q, and assume
   2M m=P m+2Q+C,
   1≤P/2≤M−1, 1≤Q/m≤M−1,
   H_B=2(M−1)−P≥C, H_A=m(M−1)−Q≥C.
Then the actual full mixed rank holds for n=2. The transpose follows as well. All proof steps use physical tangent/fiber labels and common nonempty opens.

## 1. Exact active-star quotient for C≥3

If m=1 the previous actual one-axis terminal applies. C=1 is covered by the complete C1 theorem, and C=2 by the K1 C2 gate theorem. Thus assume C≥3,m≥2; when C=3,m=2 the perfect equality is impossible by parity (its left side and both fiber terms even, C odd), so that case is absent. All remaining such cases have C(m−1)/(2m)≥1.

Choose the owner W coordinate word e0 and its actual W tangent star S, dimension M0=w+1=C+2, with independent single-digit neighbors V of dimension d=C+1. As in the earlier star sources, the projection of genuine pure W vectors onto S contains the dense affine open with nonzero e0 coefficient, by the independent digit-coordinate chart. There are M−M0 outside standard pure W words. Fill u of them entirely by two B-direction external fibers each, and v entirely by m A-direction external fibers each. Their coordinate blocks lie disjoint from the owner tangent and each other. We want u,v nonnegative integers summing M−M0, with
   u≤floor((H_A−C)/m),  v≤floor((H_B−C)/2).
Such a choice always exists: the sum of the unrounded capacities is, by the exact perfect equality,
   (H_A−C)/m+(H_B−C)/2
    = M−M0 + C(m−1)/(2m).
This is at least the outside count plus1, so the sum of floors is at least the outside count (being an integer strictly greater than that count minus1). Both capacities are nonnegative by the given H gates.

Using those outside fibers and quotienting their filled blocks leaves active inclusive counts
   P'=P−2u, Q'=Q−m v,
with exact perfect equality 2M0 m=P' m+2Q'+C, and H_B'=H_B−2v≥C, H_A'=H_A−m u≥C. There are enough external fibers for the allocation: indeed the exact equality expresses the first unrounded capacity as P/2−1−C/(2m), so P'≥2+C/m>2, and the second as Q/m−1−C(m−1)/(2m), so Q'≥m+C(m−1)/2>m. In particular the lower density gates hold; upper gates follow from the H bounds. The actual active owner tangent is now the full W=S tangent in the W direction (star dimension M0). External W parameters can be considered arbitrary in S initially and lifted via the dense genuine pure chart after proving a nonzero minor. All A/B coordinates remain genuine.

Thus it suffices to prove the analogous theorem for an actual single core vector space W of dimension M0=C+2, with arbitrary vectors permitted, because its rank witness requiring arbitrary external W vectors in S is an open condition.

## 2. Reduce B width to a controlled terminal

In the active single-core state write P for P'. The H_B gate implies P≤M0. The H_A gate plus equality is
   H_A=((P−2)m+C)/2≥C,
or (P−2)m≥C. Since C>0, P≥3. Put
   r=M0−P (so 0≤r≤C−1),  t=P−2=C−r≥1,
   d=C+1, x=P−1=d−r.
Keep P and the one owner fixed. Use the existing actual zero-owner B peel whenever removing a block of width q=2/gcd(P,2)∈{1,2} leaves m1=m−q≥1 satisfying t m1≥C. This is an actual directional-only full block, because the inclusive P B labels and the allocated A labels have complementary densities in [1,M0−1], and the lesser-density projected theorem applies. The residual Q1=((2M0−P)m1−C)/2 is integer by the choice of q. Its density is at least M0/2−C/(2m1)≥1, its H_A gate holds by the rule, and the other H gate is unchanged. Thus every removal is a valid induction implication with common physical rank opens exactly as in the earlier zero-owner theorem.

Stop at the smallest positive width in the original congruence class mod q with t m≥C. If m=1 the one-axis terminal applies. Otherwise m≥2 and minimality implies
   m < C/t+q ≤ r+1+2 = r+3,
where C/(C−r)≤r+1 holds for 0≤r≤C−1 (equivalently r(C−r−1)≥0). We prove this remaining actual seed.

## 3. Exact slot counts

Retain d=C+1 neighbor dimensions, owner e0, and define D=d+r+1=M0+r. The number A_ext=Q−1 of external A-fibers obeys
   2 A_ext=(m−1)D+r,
by the exact perfect equality. We will use one B' coordinate slot for each of the m−1 complementary B basis vectors. Choose per-slot integers e_j with
   0≤e_j≤t=C−r,    e_j≡D mod2,
   ∑_{j=1}^{m−1} e_j=r.
These always exist at the chosen terminal:
- D and t have the same parity. If even, the total r is even by the displayed equality, and the total capacity (m−1)t≥r follows from mt≥C. Allocate in steps2 between zero and t.
- If odd, r≡m−1 mod2. The bound m<r+3 gives m−1<r+2; by this parity, m−1≤r. Thus there is adequate minimum capacity1 per slot, total capacity (m−1)t≥r, and the parity matches. Allocate the rest in increments2 up to t.
For each slot put a_j=(D+e_j)/2 and s_j=d−a_j. They are integers, s_j≥0 because e_j≤t=d−r−1. Their sum ∑a_j=A_ext. Also
   a_j=r+1+e_j+s_j,   x=1+e_j+2s_j.
Partition the r independent first-strip directions into groups of cardinalities e_j. This will assign each exactly once.

## 4. Explicit physical active rank witness

Use owner e0⊗a0⊗b0 and A basis a0,a1, B basis b0,b_1,...,b_{m−1}. Its cone tangent kills all W at a0⊗b0, e0 at a1⊗b0, and e0 at a0⊗b_j for every j. The remaining quotient has
- first strip V at a1⊗b0;
- for every slot j, second block V at a0⊗b_j and last block W at a1⊗b_j.

Choose V=U⊕R, dim U=x=P−1, dim R=r, with independent bases, and choose Λ diagonal on a basis of U with all eigenvalues distinct. Place the x external B-fiber labels u⊗(a1+λ_u a0), one per U basis vector u. Their b0 columns fill the first U coordinates, and each b_j column has last(u)+second(λ_u u) in slot j. These columns are independent, and after quotienting them the first strip is R; the second in each slot remains V; the last is C e0⊕R with last U identified with minus second ΛU.

For a given slot j, partition the U basis into one coordinate u0, e_j distinct coordinates u_l (one for each of its assigned first R directions v_l), and s_j disjoint pairs u'_h,u''_h. The required count is x=1+e_j+2s_j; this partition can vary by slot, since second/last blocks are disjoint. Add exactly a_j external A-fiber labels:
- for each of all r basis directions v_l of R, a label v_l⊗b_j;
- for each of the e_j directions assigned to this slot, a duplicate label (v_l+u_l)⊗(b_j+b0);
- one label (e0+u0)⊗b_j;
- for each of the s_j pairs, a label (u'_h+u''_h)⊗b_j.
Their a0 columns in the second slot span independently exactly R, the e_j single u_l, u0, and all pair sums. This span L_j has dim a_j=r+e_j+1+s_j. Modulo it, their a1 columns give:
- all r last R coordinates;
- for each allocated duplicate, its last R (already present) plus the corresponding first R, and a second term −Λu_l which lies in L_j;
- the last e0;
- the s_j independent second quotient differences −Λ(u'_h+u''_h), nonzero modulo their pair sums because Λ has distinct eigenvalues.
Thus each slot fills all its remaining last and second dimensions, and exactly its assigned e_j first-strip directions. Distinct slots use disjoint second/last blocks and partition the entire first R, so the full remaining quotient is spanned. The counts match the exact perfect equality. All specified vectors are actual external W vectors in the single-core active model, and actual A/B vectors.

## 5. Lift back to the original core

At the active single-core level the seed is an exact rank witness; successive genuine zero-owner full-block peels therefore prove its original active dimensions. The resulting full rank is a nonempty polynomial rank-open in the actual single-core mixed parameters with the owner W vector e0 fixed. This last fact follows either directly from our witness (owner always e0) and the common-open peel proofs, or by a W-basis change fixing the owner choice after any full rank witness. Intersect the open with the dense set where every external active W vector has nonzero e0 coordinate. Lift each chosen active external W vector independently by the physical pure chart from §1. The original outside words are filled by the fixed genuine coordinate fibers there, so their extra chart coordinates do not alter the active quotient or its nonzero rank minor. The original owner is the fixed true pure e0, with W tangent exactly the active star, and all A/B labels are unchanged. This gives the original actual full rank. No arbitrary nonpure core direction was used as a final external label.

The result includes every one-owner mixed perfect seed with one width2, arbitrary other width, under the stated H/density gates. It does not claim all larger widths, multiple owners, seed-choice existence for arbitrary pure perfect parent, nonperfect ranks, Lean validation, or priority.
