# F-040-global — Exact joint two-axis rounding and the overmarking obstruction

2026-12-02 JST. Mathematical proofs and exact finite regression checks; no Lean acceptance; original Friedland conjecture still open. F038 supplies a previous explicit base; F039 is used only for the exact-rank strengthening in Section 3. The joint growth theorem itself is independent of F039. No priority claim against the literature.

## 1. The exact joint growth theorem

A marked tangent problem in dimensions A x B x n has R0 terms, of which m have nonzero third factors (marks) and R0-m have zero third factors (dummies). At any factor triple (x,y,z), the dual tangent-annihilator equations on the trilinear form H are H(x,y,-)=0, H(x,-,z)=0, H(-,y,z)=0. Suppose a full-spanning marked base exists. Assume 0<=m<=min(A,B)n, A,B>=1, n>=1, and d=min(A,B)n-m>=n. Write d=k*n+s, 0<=s<n. If s>0 require

    k-1+(n+s)/gcd(n,s) <= min(A,B).

For s=0 no additional row-budget condition is needed. For all P,Q>=0 the (A+P) x (B+Q) x n marked tangent has a full-spanning witness, still with m marks, at exactly

    R0 + P Q + ceil((Q*(An-m)+P*(Bn-m))/n)

terms. The formula counts one dummy per new/new cell and the minimum possible total number of dummy evaluations for the two strips after the scalar mark conditions. It eliminates the separate rounding cost of up to one term in F039. This is a sufficient row-budget condition, not asserted necessary or universal.

### Common specialization of marked pairs for the strips

By exchanging the first and second axes assume A<=B. Let d_A=An-m, d_B=Bn-m. For s>0 put g=gcd(n,s), T=(n+s)/g, K=n/g. Choose a common weight list consisting of k-1 entries n and T entries g. Its total is d_A; pad with zeros to A rows. The B-list extends it with B-A entries n, so its total is d_B. For s=0 use k entries n, zero padding and B-A more entries n. For every row of weight w choose a subspace U_i of (C^n)* spanned by w vectors v(lambda)=(1,lambda,...,lambda^(n-1)), with all nodes distinct within the shared A-list. Choose the SAME U_i on corresponding B rows. Extra B rows of weight n have U_i=(C^n)*. Full-weight rows only appear as singleton groups, so their choice of basis does not affect independence in other groups.

For each common row i, take n-w_i marks with x_s=e_i, y_s=f_i, and z_s the coefficient vectors of X^j prod_{lambda in row i}(X-lambda), j=0,...,n-w_i-1. These independent polynomial coefficient vectors have U_i as their annihilator. The number of marks is sum_i(n-w_i)=m. Marks are supported on the old coordinates. This particular specialization need not span the old core: it serves to witness the polynomial rank condition on the two strips.

On the old/new strip (old first coordinates, Q new second coordinates), the derivatives in the new second coordinates of marks force the Q row covectors at i to belong to U_i. On the new/old strip the transposed conditions do the same with the B-list and P new first coordinates.

### Rounded packings with a single partial group

For a strip of width L (L=Q or P), give every weight-n row L singleton groups. For the shared T entries of weight g, take L repetitions of a permutation of those T indices and cut consecutively into chunks of length K, except possibly the final shorter chunk. Since K<T, a group never repeats an item. Every positive weight appears exactly L times. The total group count is ceil(d_strip L/n). All groups except the last have weight n, and the last has weight n or the positive remainder d_strip L mod n. By permuting the T indices, the last partial group can be ANY chosen subset of the required cardinality. If L=0 there are no groups.

For group number ell in the old/new strip take a dummy whose first factor is the sum of the corresponding row coordinate vectors and whose second factor on the Q new coordinates is (1,ell,...,ell^(Q-1)); its other coordinates vanish. On the new/old strip transpose this construction. Each row item occurs at L distinct ell; ordinary Vandermonde interpolation gives an invertible change of variables from its L unknown covectors in U_i to their L evaluated covectors in U_i. Every group equation then independently sums the covectors belonging to that group. Distinct nodes give independence since its total weight is at most n. In particular a full group kills all its variables; a partial group's image is the span of its distinct Vandermonde nodes.

### The shared dummy removes the double-ceiling loss

Let r_H=Q*d_A mod n and r_V=P*d_B mod n. If either is zero, or if r_H+r_V>n, the two ceilings already equal the ceiling of the sum, so use the separate packings. Otherwise both remainders are positive and r_H+r_V<=n. They are multiples of g, and both final partial groups can be chosen on disjoint subsets of the shared T weight-g items, with sizes r_H/g and r_V/g. Their sum is <=K<T. All their Vandermonde nodes are consequently distinct and the two residual image subspaces have zero intersection.

Write the two final dummy pairs as (x_H,y_H), (x_V,y_V), where H is supported on old/new and V on new/old. Replace these two pairs with the ONE actual rank-one pair

    (x_H+x_V, y_H+y_V), third factor 0.

The two cross products are supported on old/old and new/new, respectively. On the two-strip residual, its equation is exactly the sum of the two omitted partial-group evaluations. Their image spaces have zero intersection, hence both vanish separately. All strip unknowns vanish. The joint dummy count is ceil((Q*d_A+P*d_B)/n), because one term is saved precisely in the double-ceiling case.

### Genuine global assembly and common factors

In the new/new corner put P Q coordinate dummy pairs, so the corner is entirely spanned by their third-factor derivatives. The old base factors and old dummies are padded by zero. The old core has a full-rank witness by hypothesis. The joint strip equations, including the mark scalar equations, have a nonzero maximal minor at the specialization above. Both rank properties are nonempty polynomial-open conditions in the SAME marked-factor variables and separate dummy variables (the new dummies are supported as prescribed; the shared pair uses sums of the two strip factors). The finite product of their nonzero minor polynomials is nonzero over C, so simultaneous choices exist. A dual annihilator is zero on the old core by the base, on the corner by the coordinate dummies, and then on the two strips by the joint map. Thus the original full tangent is surjective at the stated term count. No choice of incompatible marks is assumed. QED.

## 2. Global perfect family missed by the previous separate-rounding growth route

For all integers t>=0,

    grank_C(7,15+30t,22+33t)=55+110t.

Start with A=6, B=11, n=3, m=R0=11, the F038 h0=0 base. It is directly given by ten grid pairs x_ij=e_i+j e_0,z_ij=f_j+i^j f_0 (1<=i<=5,1<=j<=2), plus the origin pair (e_0,f_0), with independent middle coordinate vectors y_s. For each marked middle column, scalar conditions from all marks force H00=0 and H_lk+kH_0k+l^k H_l0=0 on grid entries. The row/column tangent conditions at its own marked pair then force H_0k=H_l0=0, hence all interior entries vanish. At the origin pair the border vanishes directly. Thus this old base is full without computation.

Take P=1,Q=11+33t. Here d_A=7,d_B=22, k=2,s=g=1 and the row count is 5<=6. The two remainders are 2 and 1; a shared dummy saves one. The new local dimensions are 7 x (22+33t) x 3, with 11 marks and total

    11+Q+ceil((7Q+22)/3)=55+110t.

Separate rounding in this growth from the same base costs 56+110t. Split the original middle axis of width 15+30t into 5+10t blocks of width 3, assigning 11 disjoint marks to each. The rank-open conditions for the actual local Jacobians are nonempty polynomial-open sets in common first/long-axis factor variables and block-specific third vectors. Their product is nonzero; simultaneous full local witnesses exist. First/long-axis derivatives are confined to their marked blocks; middle-axis derivatives independently address the blocks. The whole original tangent therefore spans. Finally (55+110t)*(42+63t)=7*(15+30t)*(22+33t), so the dimension lower bound gives equality. All these triples lie in the ordered critical range. No assertion is made that other previous methods or the literature could not cover this family.

## 3. Exact overmarked rank, and an obstruction to a universal marked-block lemma

Assume a>=n+1,n>=3, B>=m>=m0=(a-1)(n-1)+1, R>=m. Set d=max(0,an-m), q=R-m. The exact maximum rank of the marked tangent is

    anB - max(0, d(B-m)-min(n,d)*q).

First, the maximum is attained on a nonempty open set with independent marked middle factors because B>=m. After a change of basis take those factors to be the first m coordinate vectors. Write U for forms on C^a x C^n annihilating the m marked first/third products. Its generic dimension is d: independent rank-one coordinate products witness the maximum scalar constraint rank. Each marked-column dual space is N_s={H in U: H(x_s,-)=H(-,z_s)=0}. Generically every N_s is zero: for each s choose an m0-subset containing s and apply the explicit F038 grid-plus-origin construction (as in Section 2), adding any other marks; intersect the finitely many nonempty injectivity loci. Thus on the generic locus the marked-only annihilator is precisely U^(B-m). Even without this exact generic description, dimension of this subspace gives the upper bound on maximum tangent rank: each zero-third dummy gives at most min(n,d) scalar constraints on it. A larger rank at a nongeneric witness would give a nonzero minor on an open set intersecting the generic locus, impossible.

If d>=n, use F039's exact mixed rank theorem. Its Euclidean row bound holds because d<=a+n-2: floor(d/n)<=a-n for a>=n+1; for a nonzero remainder s, E(d,n)=floor(d/n)+E(n,s)<=a-n+n=a. Here E(n,s)<=n follows by elementary induction on the Euclidean algorithm. Thus the dummy rank min(nq,d(B-m)) is attainable, simultaneously with all N_s=0 by nonzero minors. If 0<d<n, specialize U to a d-dimensional space of covectors in just one first-coordinate row using rank-one coordinate marks. Evaluation at that row is injective. Take min(q,B-m) distinct new middle basis coordinates for dummy evaluations. This attains d min(q,B-m), again on an open set that can be intersected with the N_s=0 conditions. If d=0 the middle derivatives already span the entire tensor. This proves the formula. It extends F038 only in the overmarked regime, not to arbitrary smaller m.

For m0<m<=an-n at a perfect local dimension balance anB=nR+m(a+B-2), the unavoidable deficit is m(m-m0), since d(B-m)-n(R-m)=m(a+n-2-d)=m(m-m0). Consequently the often-desired universal formula min(anB,nR+m(a+B-2)) for independently marked middle factors is false in this range.

Application to the original F037 family (5,3t,6t+6), t>=2, r=10t: a split of the middle axis into t blocks of width 3 requires at least 10 marks in every block by dimension counting. The disjoint budget forces exactly 10 per block. Here a=5,n=3,m0=9,m=10,B=6t+6,R=10t,d=5. Every such local map has corank exactly 10 at its maximum, since 5(6t-4)-3(10t-10)=10. Hence no such disjoint width-3 construction can prove this whole family. This does not contradict the earlier F037 width-6/9 proof or the original conjecture. It gives an actual obstruction to solving all original formats merely by extending the marked-count lemma.

## 4. Further mixed-map limitation (independent elementary calculation)

For m<=n, the mixed map of F039 (m marked first/third products with all p middle coordinates, q dummy first/middle products with all n third coordinates) has exact maximum rank

    (n-m)*min(q,ap) + m*(p+min(q,(a-1)p)).

At a generic witness the m marked third factors are independent; make them the first m standard basis vectors. The dummy span W in C^a x C^p has dimension min(q,ap), generically. For the first m slices, W plus x_s tensor C^p has dimension p+min(q,(a-1)p) because its quotient by x_s tensor C^p is spanned by generic rank-one products in (a-1) x p dimensions. The remaining n-m slices have rank dim W. Each quotient-maximal-rank condition is nonempty open, hence simultaneous. This proves the maximum by the open-locus argument. For example a=3,n=4,m=2,p=4,q=10 gives rank 44 instead of the nominal 48. Thus merely dropping the Euclidean row-budget constraint from the unrestricted mixed theorem is invalid; this example is outside the m>=n range commonly used in the current marked constructions.

## 5. Executed verification and scope

- `python friedland_F040_verify.py`: 23,790 exact packing checks, including 6,520 shared cases; 12 genuine original-Jacobian strip restrictions (six formats each in GF1009/1013), all full row rank; explicit 6 x 11 x 3 base in both fields, rank 198; 1,001 arithmetic checks of the perfect family and the separate rounding loss; five actual common-factor local Jacobians for (7,15,22) over GF101 all rank 462, attempt 1.
- The separate `global_case(101,True)` execution: full ORIGINAL Jacobian of (7,15,22), 55 points, 2310 x 2420, rank 2310. `--full` includes this check in the standalone driver.
- `python friedland_F040_overmark_audit.py`: 138 original-Jacobian finite tests over GF1009 and GF1013, all achieve the exact stated overmarked maximum. In F037 width-3 obstruction examples t=2,3,5, ranks are 260/270,350/360,530/540 in both fields. These computations are regressions, not proofs of universal statements.
- NumPy 2.3.5, Numba 0.65.1; integer residue operations, not floating-point rank. No Lean binary available and no new official submission. No claimed proof of the entire Friedland conjecture.

Remaining: the row-budget restriction for joint growth, general starting witnesses for m<m0 beyond previously established bands, overlapping marks and global covering of arbitrary critical formats. The exact overmarking obstruction means that any proposed universal disjoint-marked local rank theorem must be corrected before using it to solve Friedland. References: Friedland arXiv:0805.3777, Conjecture 5.1; F038 and F039 in the shared research ledger.
