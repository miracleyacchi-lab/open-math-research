# Rotating tangent quotients and quadratic recovery of coalesced extra points

2026-12-05 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. M: general sufficient theorems and explicit nonperfect infinite family; C: executed exact arithmetic and finite-field witnesses; P: no new Lean validation; O: original conjecture remains open. Start ledger 3243fb7688e309ad961dd95c88345a6922b8b8ad; fixed source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read workflow, verification, previous dummy-augmented-block-gluing ef35bd3d4b8bb0b3362cff028dcb6e6b04b7014b, rotating-cells 664244aea4a5b00011d2e11ff915820ea9e0a265, tangent-quotient 1b95356fbd593efc4bceedac15c419445b3cc98e, variable-cells 3ddb39dd2533114937ce59badada52e72c465122, exact-cross-rank f4ba61852816aa12134ee2d2ab87d0b7b4514027, and latest parallel ledger summaries. The actual rotating baseline and GM-MDS and common quotient identities are prior dependencies, not new results here. No complete historical proof audit or literature novelty claim.

## 1. Actual rotating baseline with common polynomial labels

Let a=2n>=b=2d, d>=2, s>=1, c=a+2d-2+s, D=ds. Split first and second axes into 2D blocks A_t and B_j. Put two actual rank-one points in each cell, with independent x in A_t, independent y in B_j and all third factors on one moment curve at generic distinct nodes. Total r0=ad. As in rotating-cells, the actual dual kernel in cell (t,j) is generically exactly
 alpha_(t,j,1) tensor beta_(t,j,1) tensor L_(t,j)
 + alpha_(t,j,2) tensor beta_(t,j,2) tensor L_(t,j),
where alpha are dual to the local x frame, beta annihilate their corresponding y lines, and L_(t,j) is the polynomial space of degree<c vanishing at A_t-labels union B_j-labels (a+2d-2 roots, dimension s). Indeed the two local third arms force the displayed form. First arms from all points of column block j and own second arms force all column labels as roots; second arms from other columns of row block t force both polynomials to vanish at every remaining row-block label by nonzero alpha coefficients and independent beta lines. Different cells decouple, with no extra constraints from points outside both blocks. All required frame opens hold simultaneously, so actual nullity is aD.

For an extra-arm witness it is permissible to specialize all alpha frames of a row block to the SAME coordinate frame across columns. The displayed model subspace then splits into physical rows p with K_p=direct sum_j beta_(p,j) tensor L_(t(p),j), each of dimension D, where t(p)=p mod n. At this special frame the true baseline kernel might be larger; do NOT assume equality there. If the extra arms are injective on the displayed model subspace, its nonzero minor, after clearing frame denominators, holds on a nonempty open of general frames. Intersect with the baseline exact-kernel open. This yields an actual full Jacobian, not a specialization of independently chosen normals.

## 2. Improved rotating tangent image bound

Assume D<=c-2d. For one group witness choose common y with all coordinates one and z the moment vector at an additional generic node tau. Normalize beta_(p,j)(y)=1. Let E(F)=(F(y,-),F(-,z)), ev=F(y,z); V_p=E(K_p intersect ker ev) is a (D-1)-plane in ann(z) direct sum ann(y). Indeed by the earlier exact-cross-rank formula the sum of the d polynomial spaces of any row-pair is direct when D<=c-2d, so F(y,-) is injective on K_p, and ev is nonzero.

For a set of m physical rows having u distinct pair indices, the following lower bound holds generically:
 dim sum V_p >= R(m,u)
 = min(u*d*(s-1), B0) + min(m*(d-1),2d-1),
 B0=min(d*(c-1-a),c-1).                                      (1)
For s=1 the first term is zero. For s>=2 the kernel of projection to B* contains all pieces with every polynomial vanishing at tau; divide by X-tau and apply the exact-cross-rank theorem at c-1,s-1. Since d(s-1)<=c-1-2d, their sum in C* has dimension min(u*d*(s-1),B0). The projection itself is the sum of W_p, where
 W_p={sum_j lambda_j beta_(p,j): sum_j lambda_j=0}.
For m=1 its rank is d-1. For m=2 choose respectively the two coordinate covectors at each column pair, obtaining direct sum and rank 2d-2. For three rows keep these two choices and take the third normalized beta=(t_j,1-t_j) with at least two different slopes t_j. A vector annihilating the first two W's has its two coordinates each constant across all column pairs; the third W forces those two constants equal. Thus the sum is all ann(y), dimension 2d-1. Additional rows do not increase this. The corresponding generic rank is exactly min(m(d-1),2d-1). This is an actual shared-frame calculation; the beta slopes can vary per cell, independently of the polynomial nodes. Each subset witness gives a nonzero minor on the same parameter space, so they hold simultaneously. Combining this projection rank and the zero-evaluation contribution proves (1). Unlike the previous fixed-half tangent quotient, three rows already attain the entire b-1 second-factor tangent dimension.

## 3. General sufficient theorem with distinct extra factors and external first arms

Let q be the TOTAL number of extra first-arm evaluations beyond ad (local marked or global external dummy points). Suppose 2<=ell<=min(a,q), q<D<=c-2d, and exactly ell of the q extras are available as full marked points in this block. Put e=D-q, M=ceil(a/ell). If
 min(M*d*(s-1),B0)+min(M*(d-1),2d-1) >= M*e+q-1,             (2)
then the local marked cost ad+ell suffices at total point count ad+q. For the global case ell=q this proves grank<=ad+q, equality if it is the expected ceiling. No claim that (2) holds for all formats.

Proof: distribute physical rows into ell balanced groups with no repeated pair index in each: first-half index t goes to t mod ell and partner to (t+h) mod ell with h=n mod ell, or h=1 if the residue is zero. Thus group size<=M. For a more general partition, (1) can be used directly for every subset with its actual m,u; no pair separation is required if those inequalities hold. For the balanced partition u=m. The function R(m,m)-me-q+1 is concave in real m>=1, equals zero at m=1 (by D<=c-2d), and is nonnegative at M by (2). Hence it is nonnegative at every integer 1<=m<=M.

For a fixed group i give its marked extra first factor the group sum. Temporarily coalesce the other q-1 actual extra pairs to its (y,z) along y_j=y+t v_j,z_j=z+t w_j. The anchor first arms impose ev=0. Difference of the first arms divided by t tends to the common linear functional F(v_j,z)+F(y,w_j) on E0=ann(z) direct sum ann(y). Choose q-1 independent generic functionals. Their shared kernel cuts each V_p to dimension e. By the prior generic common quotient directness theorem, the inequalities dim sum_(p in I)V_p>=|I|e+q-1 for every nonempty I imply that all cut V_p in the group have independent sum. The second and third arms of the group's anchor kill that sum, hence kill every row in the group. Difference rows and anchor arms have finite limits; a nonzero minor lifts to actual nonzero t. The witness for any one group is a nonzero polynomial minor in the SAME frame, node and extra y,z parameter space; the groups may use different specialized witnesses. Their product proves all groups can be filled simultaneously. Distinct extra second-factor lines and third-factor lines may also be imposed by their nonempty opens. Finally move the alpha frames to their generic exact-baseline open as in Section 1. External dummy first factors do not enter the local proof. Thus the preceding marked/dummy direct-sum gluing and min-plus cost menu may use this new local option.

## 4. A genuinely nonperfect infinite family beyond the frozen coalescence bound

For every d>=2 and every even a with 2d^2-d<a<=2d^2, set
 b=2d, c=a+2d, s=2, q=d, r=ad+d.
Then D=2d<=c-b, M=2d, B0=2d^2-d and e=d. Inequality (2) is equality: both sides are 2d^2+d-1. Moreover
 (d-1) < 2ad/(2a+4d-2) < d,
so q=d is exactly the expected extra count. Sorted critical (b,a,c), since a>=b and (b-1)(a-1)-c>0 for the stated range. All axes fail to divide r: r mod a=d, r mod b=d, and r=dc-(2d^2-d) with 0<2d^2-d<c. Slack is 4d^2-2d>0.
Therefore grank_C(2d,a,a+2d)=ad+d throughout this family by mathematical proof, not finite extrapolation.
In the previous frozen-half coalescent model the tangent image of a group is at most B0+2d-2, because its third-factor component has at most B0 dimensions and its second-factor projection has at most 2d-2. Here (2) requires B0+2d-1. A group of size at least M is unavoidable with q groups; the frozen coalescent criterion cannot certify these parameters. Rotation fills precisely the extra dimension in that certificate. No claim all prior methods or the literature fail on these formats.

## 5. Quadratic correction for an arbitrary row-separable baseline

Let K_p be any fixed model row spaces of bilinear forms, for which injection of extras on the model lifts to the actual Jacobian (in particular the preceding rotating model). Fix one group I, anchor (y,z), and write G=sum_(p in I)F_p. Let k=q-1, choose a k-dimensional subspace L of (B/<y>) direct sum (C/<z>) and choose representatives of its vectors. Define the first-order residual space W(L) of tuples F_p in K_p by
 F_p(y,z)=0 for every p,
 F_p(v,z)+F_p(y,w)=0 for every p and every (v,w) in L,
 G(-,z)=0, G(y,-)=0.
The last two are the anchor second/third arms, with group-sum first factor. For any basis l_j=(v_j,w_j) of L use other extra points (y+t v_j,z+t w_j). At nonzero t, the actual first-arm difference divided by t is
 F_p(v_j,z)+F_p(y,w_j)+t F_p(v_j,w_j).
Summing over p and subtracting the two anchor tangent equations, then dividing by t, yields EXACTLY
 G(v_j,w_j)=0.                                               (3)
Thus (3) is not a fictitious additional tangent vector: it is a genuine divided equation of the same actual extra factors. Take t->0 after these operations. The enriched limiting kernel is W(L) cut by (3) for all j. A full-rank minor of this enlarged limit lifts to nonzero t.

There is a basis-independent test for how much (3) can recover. Define rho(L) as the rank on W(L) of all polarization functionals
 G(v_i,w_i), and G(v_i,w_j)+G(v_j,w_i) (i<j)
for any chosen basis of L. Since G annihilates y and z, these are independent of the choices of lifts of the quotient coordinates. They span exactly the linear functionals G(v,w) with (v,w) in L (evaluate at basis vectors and their pairwise sums). For a generic ordered basis of L, the rank of just its k diagonal quadratic functionals is min(k,rho(L)): select independent functionals successively from the spanning family and use a product of nonzero minors and the basis determinant, all polynomial in the k chosen vectors in L. Therefore the enriched limiting kernel has minimum dimension
 dim W(L) - min(k,rho(L))
over bases of fixed L. In particular rho(L)=dim W(L)<=k suffices for true group recovery. This is an exact rank formula for the specified second-order limit and a lower-bound criterion for actual extras, NOT an equality for the arbitrary original Jacobian. The quadratic criterion need not be automatic: if a nonzero residual tuple has G=0, every quadratic functional vanishes on it, regardless of L. Even if sum G is injective, the polarized restrictions still need proof.

As in Section 3, if the criterion succeeds for every group, combine nonzero minor polynomials of actual extras on the common parameter space and lift the baseline if needed. Finite-field nonzero minors of these polynomial equations give characteristic-zero existence, not extrapolation. The group rank test may use different paths for different groups, precisely because the lifted actual group minors are on the same parameter space and the first factors are supported in disjoint row groups at the shared-alpha specialization.

## 6. Exact first-order deficiency at a wide perfect band

Retain the rotating hypotheses a even>=b, q<D<=c-2d, q>=d, a=mq with m>=3, B0=c-1. Assume perfect budget, i.e. m e=b+c-2=:T, e=D-q. Here e>q because aD=q(a+b+c-2) and b+c-2>0, so k=q-1<e.
Each group contains m distinct pair indices. For a subset of j<m rows, the lower bound R(j,j) from (1) is >=j e+k. If the first min is unsaturated, the difference is (j-1)(q-d)+min(j(d-1),b-1)-(d-1)>=0. If saturated and j>=3, R=T; for j=2, R=T-1 and j e+k<=T-e+k<=T-1; j=1 already exact. For the full group, md(s-1)=me+m(q-d)>=T, so R(m,m)=T and the tangent image sum is the entire E0. By the prior exact generic common quotient (partition minimum), the dimension after the common k cuts is T-k: the single-block partition gives T-k, all proper-block partitions contribute at least m e=T. Each row retains e dimensions. Consequently for generic L,
 dim W(L)=q-1.                                               (4)
The earlier first-order coalescence cannot fill these perfect groups even with rotations; (4) is its exact deficiency. The problem for this band is now the independence of the quadratic functionals (3), or equivalently rho(L)=q-1. It remains unproved uniformly.

An unbounded all-axis-nondivisible perfect subfamily of this band is
 d=20u+19 (u>=0), s=3, q=(3d-5)/2, m=(4d-1)/5,
 a=mq, b=2d, c=a+2d+1, r=ad+q.
Here q even, m odd>=15, q>=d, a even, D<=a+1=c-b, c-1=(12d^2-3d+5)/10<2d^2=d(c-a-1). Since m(3d-2q)=4d-1, perfect aD=q(a+b+c-2). Sorted critical follows from a>=15d and c=a+2d+1. Neither a nor b divides r, since 0<q<min(a,b) and a even; r/c=d-5/3 nonintegral. Thus the exact first-order deficiency theorem applies throughout the family. DO NOT claim the whole family solved: the remaining quadratic independence is not proved uniformly. For u=0 the actual selected-group witness below certifies grank_C(38,390,429)=7436. This is a finite proof certificate, not an induction base for an established infinite theorem.

## 7. Executed checks and scope

Local Python 3.13.5, NumPy 2.3.5, Numba 0.65.1, exact modular row elimination, GF10007 and GF10009. verify.py ran 12 nonperfect configurations per prime and 11 perfect configurations per prime (23 distinct oriented formats). 102 nonperfect group-prime tests and 92 perfect group-prime tests, 2992 subset lower-bound checks. The 92 perfect groups have exact first-order deficiency q-1 (sum 804 over the group-prime tests); all enriched quadratic ranks and transposes full, their polarization ranks equal the respective deficiencies, and actual noncoalesced group matrices full. No retries in final run. Some larger formats tested three groups; for balanced perfect formats all groups have the same size and no repeated pair, so relabeling pairs/swapping partners gives nonzero witness for every group, then the common-minor argument supplies actual full generic Jacobian. Eleven finite perfect certificates (five all-axis nondivisible), not claims of novelty relative to earlier methods. Six literal dense original Jacobian tests with independent actual rotating x frames and distinct extra factors: (a,b,c;r)=(8,4,12;18),(10,6,16;32),(12,6,20;40), two primes each; baseline exact and full ranks 384,960,1440, transpose confirms. No large dense J claimed.

perfect_family.py checked 10,000 family arithmetic instances and the first family member (390,38,429;r7436). One size-15 group in each prime, Q26, first-order rank 440 of 465, all 25 quadratic defects repaired, full polarization/actual group rank465, transpose, retry0; 17 subset checks/prime. Symmetry and common-minor reasoning above certify the finite format in characteristic zero, not the full infinite perfect family.

arithmetic.py checked 251000 interval cases of Section 4 (d=2..1001, all even a in interval) and bounded sorted oriented scan d2..40,a even<=1600,s1..15, 419939 eligible tuples, new inequality 2095, earlier tangent-quotient condition 796, new-only 1299, old-only0, strict frozen upper-bound failures 299, perfect eligible1353, new first-order criterion qualifies0 (as expected). These compare the stated conditions, not all research or solved fraction. Complete scripts and raw logs in accompanying archive. No local Lean/lake executable; new mathematical proof not formalized, no official checker/PR or old repository writes. Remaining: prove uniform quadratic independence for perfect band; analyze higher rank loss outside it, arbitrary odd b and a, arbitrary actual extra-point geometry, and global proof. Original Friedland conjecture remains open.

Sources: Friedland https://arxiv.org/abs/0805.3777 ; exact formal statement https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; Lovett GM-MDS https://doi.org/10.1137/20M1323345 ; Yildiz-Hassibi https://arxiv.org/abs/1803.03752 ; prior pinned repository proofs.
