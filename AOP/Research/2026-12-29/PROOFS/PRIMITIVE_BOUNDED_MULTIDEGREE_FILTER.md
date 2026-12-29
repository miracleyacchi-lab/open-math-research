# Bounded primitive multidegrees: finite defect residue filter beyond SL divisibility

30 December 2026 JST. Standalone characteristic-zero theorem; conditional only on an independently proved ceiling in the same format. Not a general AOP proof or Lean certificate. Uses literal tangent space; no generic surrogate subspaces.

## 1. Definition and primitive degree bound

Let V=⊗_{i=1}^k V_i, dim V_i=a_i, N=∏a_i, D=1+Σ(a_i−1), and m>0. Work in the polynomial ring R in all scalar coordinates of the m unrestricted actual pure marks X=(x_{ji}) with complex coefficients, and its fraction field K. Write W(X) for the generic span of their literal affine tangent images of generic rank R_m. If δ=N−R_m>0, the primitive polynomial normal exterior representative w(X) of Λ^δ W(X)^⊥ exists by clearing denominators and dividing the gcd in R; see AOP-2-Primitive-SL-Divisibility-Ceiling-to-Floor.md. Polynomial scalar normalization is unique up to nonzero C*. Independent scalings and permutations of labels give its common block degree d_i for every x_{ji}. Product SL equivariance gives m d_i+δ≡0 (mod a_i).

We claim the further bound
    0 ≤ d_i ≤ D−a_i .
Fix a label j and a factor i. Over the fraction field of all OTHER scalar blocks, let W_0 be the tangent sum of the m−1 other marks; it does not depend on x=x_{ji}. The actual i-th arm of mark j is the constant subspace A=(⊗_{h≠i} x_{jh})⊗V_i of dimension a_i, independent of x. Put l_m=dim(T_j∩W_0), where T_j is the true generic D-dimensional tangent of mark j, and d=D−l_m. Let α=dim((A+W_0)/W_0). Since A⊂T_j, α≥a_i−l_m. Select actual column generators giving a basis of W_0, then α actual fixed i-arm columns independent modulo W_0, then d−α further columns of the other arms giving a basis extension of W_0+A in W_0+T_j. The latter columns are polynomial linear in x; the former ones are independent of x. These choices are possible over the full fraction field by the generic rank, and use genuine columns of the literal Jacobian over R. Their exterior product is a nonzero polynomial representative of the top exterior line of W(X). Contract with a constant ambient volume form to identify this with the top exterior line of its annihilator (equivalently complementary signed minors), preserving degrees. The resulting polynomial vector v is homogeneous of degree d−α in the coordinates of x, with each coordinate either homogeneous of exactly that degree or zero.

Since v and primitive w span the same K-line, v=f w with f∈K*. For every irreducible prime π in R, the minimal π-valuation of the coordinates of w is 0 and all coordinates of v are polynomial. Thus val_π(f)≥0 for all π, so f∈R. In the grouped degree for x, degree of a product of two nonzero polynomials in an integral domain is additive (use highest homogeneous components); hence d_i≤deg_x(v)=d−α≤D−a_i. This argument introduces no denominator in x, no independent arbitrary conormal assertion, and works even when the rank is defective. If desired it records the refined bound d_i≤D−a_i−l_m+dim(A∩W_0), but no smallness of that intersection is assumed in the unconditional bound.

Let e_m=mD−R_m be the independence defect. Then δ=N−mD+e_m, and m d_i+δ≡0 implies
    e_m ≡ m u_i (mod a_i),   u_i=D−a_i−d_i ∈ {0,...,D−a_i}.
Therefore e_m must lie in every indicated finite modular product set. The older gcd condition only follows, but may be strictly weaker. If a_i≤D−a_i+1 then the new set automatically contains every multiple of gcd(m,a_i); the added information is typically useful for a dominant axis. One can also reduce the allowed u_i modulo a_i/gcd(m,a_i). The bound is valid for all numbers of factors, without an independently chosen normal family.

## 2. Exact conditional ceiling-to-floor filter

For a nonperfect format take m=floor(N/D), r=m+1, Δ=rD−N>0, and suppose the actual r-term derivative is certified onto in this exact format. G=lcm_i gcd(m,a_i). Let ν(e)=min{n≥0:n(n+1)/2≥e}. From strict growth of positive generic losses, if e_m>0 then
    e_m+ν(e_m)+1 ≤ Δ.
Proof: l_j=dim(T_x∩sum of j−1 generic other tangents), nondecreasing. If l_j=l_{j+1}>0 and j≤m, then all (j−1)-subsets of j generic labels intersect T_x in the same l_j-plane by equal-dimension inclusion. Fix generic x, and replace one label at a time, giving a constant rational-map value in the Grassmannian on a dense open of the (j−1)-tuple space. That l_j-plane lies in all generic W_{j−1}: closed containment on the fixed generic-rank open extends from the dense open. Their intersection is invariant under the product GL, which acts irreducibly on V (coordinate diagonal tori separate tensor monomials; elementary matrices connect them), and is proper because (j−1)D<N. Thus intersection=0, contradiction. Positive losses grow strictly up to l_r. Summation gives e_m≤(l_r−1)l_r/2 and Δ=e_m+l_r, proving the inequality. This proof of strict growth concerns the unrestricted generic family, not restricted degenerations.

Consequently, if no positive integer e satisfies all
    G|e, e+ν(e)+1≤Δ,
    for every i there exists 0≤u_i≤D−a_i with m u_i≡e (mod a_i),
then e_m=0; lower ranks independent by restriction and higher ranks full by extension from the certified ceiling. This is an exact finite *arithmetic* test, not a point-rank computation or proof of that ceiling.

## 3. Explicit infinite example beyond the old gcd/triangular bound

Fix a=5, k=5 and b=855n+6 for n≥1, c=4b−28. Then 5≤b<c<4(b−1), L=b+3 and D=5(b−5). Straight division gives m=4b−9 (since b>45), Δ=200, E_m=5b−m=b+9=L+6. Also gcd(m,5)=5, gcd(m,b)=gcd(9,b)=3, gcd(m,c)=gcd(19,c)=1, hence G=15. The old triangular condition leaves e=15,30,...,180 plausible, since e=180 has ν=19 and 180+19+1=200, while e=195 is too large.

The last-axis bounded residue tests require e≡19u (mod c) with 0≤u≤L=b+3. As c>200 and 0<e≤180, write 19u=e+q c with q≥0. For b≥861, 19(b+3)<5c, so q∈{0,1,2,3,4}. As b≡6 (mod19), c≡15 (mod19). Thus e mod19 lies in {0,4,8,12,16}. But the allowed multiples of 15 through 180 have residues {15,11,7,3,18,14,10,6,2,17,13,9}, disjoint. Hence under a certified ceiling the floor is independent for every member of this infinite family. Note this is genuine improvement over the gcd/triangular arithmetic *filter*, not a novelty claim relative to each prior geometric theorem. Its ceiling codim parameter E_r−L=5 requires its own proof.

Simple fixed-format example: (a,b,c)=(3,25,33) with m=41, Δ=3,G=1,L=26. The only positive e passing the triangular test is 1, but 41u≡1(mod33) means 8u≡1, u≡29 (mod33), impossible for 0≤u≤26. Again conditional on the ceiling; this is *not* a proof in formats without a known full ceiling.

## 4. Diagnostic scan (not closure count)
A reproducible exploratory scan in companion AOP-Primitive-Bounded-Multidegree-Filter.js examines strictly L<c<(a−1)(b−1), a≤b≤120 for a=3,4,5,6,7. Among nonperfect triples left open by the older G/triangular filter, the added modular bound logically suffices *conditional on a certified ceiling* for respectively 27,216,461,791,1081 triples. No claim these ceilings all hold or these are new relative to old proofs. Example lists in the replay. Counts are only arithmetic gate coverage under the specified finite scan, not AOP progress percentages. The general theorem and explicit family above do not rely on sampling.
