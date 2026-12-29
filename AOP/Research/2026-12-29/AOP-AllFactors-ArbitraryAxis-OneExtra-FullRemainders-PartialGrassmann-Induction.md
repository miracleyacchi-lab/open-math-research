# Arbitrary-axis one-shared theorem: all remainders via minimal block and genuine partial Grassmann induction

Status: proposed mathematical extension, independent audit requested. This concerns one extra shared mark (j=1), not arbitrary multiple extras. It generalizes the exact ternary odd-endpoint truncation. It provides a useful fully enumerated local terminal for any chosen axis c under broad many-factor bounded-h size conditions, and all actual smaller-axis joint-jet calls remain genuine.

## 1. Statement and size conditions

Choose vector axis c≥2, other Segre Y of projective sum L, affine ambient M, largest projective factor block h. Include γ≥0 genuine common pure-direction fibers along this axis only. Write
M−γ=t(L+c)+q+1, t≥e2, q≥0.
Assume
L≥4c²+4c, h≤L/(4c), M≥(L+c)^4.
Then the actual grouped t marks per basis slice, with one additional true shared full mark, can attain the expected rank min(cM,cγ+(ct+1)(L+c)). Moreover the added shared mark may be taken with all chosen-axis coordinates nonzero, and the grouped+shared generic-open rank condition holds on actual point data. For a lower one-extra state whose subsequent critical rank is farther than ct+1, this is only the stated lower rank result; no claim that ct+2 necessarily fills is needed here. For an upper or perfect one-extra state it gives true fullness and monotonic neighboring ranks.

The argument is simultaneous induction on chosen axis dimension c. The same size hypotheses hold for every smaller axis, and γ is arbitrary nonnegative. The existing mixed binary theorem is base c=2. For q≥L (always lower), grouping the additional point into a singleton slice works directly: its t+1 independent Y tangents plus simple lines are subabundant since room q−L≥0, all other grouped slices independent. A true axis-vector perturbation can make the extra coordinates all nonzero without losing the rank open. For q=0, independent value lines fill each codimension-one grouped slice. Thus assume 1≤q<L for other cases.

## 2. Upper/perfect and easy lower cases

For cq<L: if q≥h, the existing reduced-slack one-shared upper theorem applies. Its h≤q+c−3 holds for c≥3; the maximum bound over 2≤k≤c−1 is (c−1)(q+1) when q≥c−3, bounded by L using L≥c(c−1); for q<c−3 directly k(q+c−k)≤2c²≤L. If q<h, use the earlier stronger upper theorem requiring L≥max_{2≤k≤c}[k(q+c−k)+k−1], which is bounded by c(q+c)+c≤L/4+c²+c≤L. Both give actual grouped+shared fullness with all axis coordinates nonzero. Perfect cq=L is already within the existing unified theorem since q=L/c≥4c+4, h≤q/4 and (c−1)(q+1)≤L.

For lower cq>L, choose the smallest d=ceil(L/q)≤c. If d<c, split the chosen axis into a d-dimensional block with dt+1 full marks and the remaining c−d axis dimensions grouped t each. The d-block receives γ'=γ+(c−d)t true common pure points from others; effective q unchanged, local room dq−L≥0. Its one-shared theorem follows either from smaller-axis induction or the binary base if d=2. The other block has t grouped per basis slice and receives γ+dt+1 common fibers, its exact effective q unchanged with offset0, hence lower independent by generic tangents/simple lines. All local opens pull back to genuine simultaneous opens and ranks sum. The resulting extra mark, initially supported only on the d-block axis, can be perturbed to have all c chosen-axis coordinates nonzero while leaving old grouped basis marks fixed and preserving rank. This is important for future recursive use of the actual shared construction.

It remains only d=c≥3, so c is already the minimal size and
(c−1)q < L ≤ c q.
The q≥L/c≥4c+4 bound in particular gives q≥c−2 and h≤q/4. If L≥(c−1)(q+1), the existing unified lower theorem applies at the exact q. We must handle the small recursive slack gap
L < (c−1)(q+1).
Put r=q+1, g=(c−1)r−L. Then 1≤g≤c−2, since (c−1)q≤L−1. Our reduced sizes will be r0=q, q0=q−1, so (c−1)r0=(c−1)q<L with deficit c−1−g.

## 3. Actual joint derivatives and surjectivity after codim-one truncation

Fix grouped t-tuples U_1,...,U_c, common P, and u∈U_1. For the c−1 nonown slices delete just Cu from their common simple lines. This is exactly the (c−1)-axis mixed state with t marks per slice, γ'=γ+t−1, effective q'=q+1. It has lower room (c−1)q'−L=g>0. By induction its actual grouped+shared derivative at u, after true pure lines are added, has rank L. Thus the combined full first-jet map
B: W_chart → ⊕_{i=2}^c C^r
is injective, image H of codim g.

More generally omit any one of those c−1 groups. The remaining m=c−2 grouped groups, with common budget γ+(c−m)t−1 (including all other original marks except u), again have effective q'=q+1. They satisfy m(q+1)=(c−2)(q+1)≤L because (c−1)q≤L−1 and q≥c−2. For m≥2 induction provides actual upper/perfect shared fullness, yielding their combined full B projection surjective. For m=1 this follows directly from the t+1 independent tangents plus simple-line argument (r≤L); c=3 is precisely this case. All these nonempty opens are simultaneous on the genuine tuples.

Hence for each of the c−1 output blocks, **that block alone maps surjectively onto the cokernel G=(⊕C^r)/H**: given any full output vector, subtract an element of H matching all other block coordinates (available by the proper-subcollection surjectivity just proved); the resulting difference is supported in this block. Since every such block image is onto G and dim G=g≤c−2, one can choose a single line in each block so that their images jointly span G (choose independent images in the first g blocks successively, arbitrary nonzero lines elsewhere). This is a nonempty open condition on the block line choices. Quotienting each block by its selected line gives a genuinely jointly surjective smaller map to ⊕_{i=2}^c C^{r0}, because H+sum of the lines is the full original output.

Exactly the same argument holds at each variable mark of any omitted tuple U_l when forming the joint span/annihilator map for the other c−1 slices: deleting that genuine simple mark gives the same (c−1)-axis lower state of room g; every proper c−2 subcollection gives upper/perfect state as just verified. Thus generic codim-one truncations of actual A_i^⊥ (dual to choosing kernel lines in output blocks) are jointly onto for each of the finitely many shared or variable marks needed below. The same actual subplane choices can be generic simultaneously: each condition is a nonempty open in the product of the actual annihilator-subplane Grassmann fibers, and finite intersections are nonempty. This is a genuine quotient-cokernel argument, not inferred from individual marginal surjectivity.

## 4. Partial joint Grassmann dominance in arbitrary c

Choose any omitted linear index l among 2,...,c. Keep all tuples except U_l fixed, and let A_i^0 be the actual spans before the t simple lines of U_l are added for each i≠l. In V_i=W_ambient/A_i^0 dimension t+r, the projected lines span S_i of dimension t, with full annihilator S_i^⊥=A_i^⊥. Choose variable actual reduced subplanes E_i∈Gr(r0,S_i^⊥). Consider relative Grassmann map of the moving U_l marks and these subplane choices to ∏_{i≠l}Gr(r0,V_i^*).

For each i, tangent Hom(E_i,V_i^*/E_i) has vertical subspace Hom(E_i,S_i^⊥/E_i), freely attained by the independent reduced-plane choice at fixed tuples. Quotient is Hom(E_i,S_i^*) using V_i^*→S_i^*. In the basis of t projected pure lines, varying p_j∈U_l contributes at its j-th component the evaluation −λ(δp_j) for each λ∈E_i, from differentiation of E_i(p_j)=0. Across all c−1 nonomitted slices, this joint derivative onto ⊕E_i^* is precisely the jointly surjective truncated derivative proved at the actual p_j in §3. Different p_j vary independently. Thus total differential is onto all normal components and vertical components, making the actual joint smaller-plane map dominant over C.

The same osculating injections as in the previous joint-fiber proof hold before the omitted U_l simple lines are added: E2(u)/T_u injects into V_1 and T_u/Cu into each other V_i, by the fixed-subspace stationary bound and generic simple-line slack t≥e2. Restriction of the genuinely general smaller annihilator planes to these injected jets shows the reduced mixed quadratic Q_red and any c−2 reduced linear planes are genuinely jointly general, with r0 rows. Independent basis choices can be used. This combines with the actual joint smaller linear B surjectivity of §3. All necessary omitted indices and at least two collision sites satisfy these properties simultaneously on nonempty opens of the same actual grouped mark and relative subplane parameter space.

## 5. Apply earlier lower graph-fiber argument to the actual reduced projections

At each collision site, restrict evaluations to the actual annihilator subplanes E_i, giving real rational maps Y→(P^{q0})^c. The grouped spans have not been redefined or artificially replaced. Their reduced leading Q/B jets are the ones just established. Their numerical conditions for the lower joint-fiber proof hold:
- h≤q0+c−3 and q0≥c−3 by the size assumptions and q≥L/c;
- (c−1)(q0+1)=(c−1)q<L, so the reduced maximum bound holds;
- c q0≥L: indeed L<(c−1)(q+1) gives c(q−1)>L+L/(c−1)−2c≥L by L≥2c(c−1).
Thus the precise **algebraic image portion** of the previous audited one-shared lower joint-fiber proof applies to these actual maps: condition on c−2 jointly general linear values, obtain jointly general restricted quadratic system, prove birational leading image by uniform collision on the remaining pair, and use nonrational complete-intersection fibers at one collision site versus rational fibers at a second to force the actual reduced projection image to have dimension L. No assertion about a hypothetical grouped state with q0 replacing q is used; only the actual reduced maps and their verified jet hypotheses.

The full actual projection map dominates this reduced one by linear projections on its nonzero domains, so its differential also has rank L at generic pure p. Adding one actual shared full mark p with all c chosen-axis coordinates nonzero gives independent copies of p in each slice plus the shared derivative of rank L. Since the original A_i codim r, the independent lower rank is c(M−q)+L=cγ+(ct+1)(L+c). This completes the missing slack gap and the simultaneous c-induction. All previous smaller-axis calls were for genuine grouped+one-shared configurations rather than separate marginals; full rank is open in the extra axis vector, so the induction's all-nonzero axis-coordinate condition is retained.

This finishes the arbitrary-c one-extra terminal under the stated broad explicit many-factor size assumptions. It does not settle arbitrary multiple extra marks (where truly simultaneous skew/mixed-axis coupling remains necessary) or formats violating the size/hypotheses.
