# Mixed-radix maximal-degree physical polynomial quotient and arbitrary packets

This is an exact projected-rank theorem (not a complete pure-secant theorem). It extends the earlier bounded-composition Hermite construction to the full mixed-radix degree of an actual doubled coordinate subproduct. No numerical seed is used. Work over the complex numbers; every displayed rank-open is polynomial in genuine Segre factor coordinates.

## 1. Actual core and old radial labels

Let W be a product of finite-dimensional complex vector spaces, of ambient dimension M. Select actual coordinate subspaces in its factors, with one selected factor written as the direct sum of two equal coordinate blocks. More explicitly, in factor F select dimensions 2u, with coordinate labels F_{e,j}, e=0,1 and 0≤j<u. Select dimensions d_1,...,d_k in the other factors. The chosen physical coordinate subproduct has dimension 2q, where q=u∏d_i. Each half-coordinate word has a mixed-radix index z in [0,q−1]. The index uses radices u,d_1,...,d_k in any fixed order; factors of selected dimension 1 cause no difficulty. Denote the two parallel actual pure coordinate words by E_z and e_z. Suppose q≥2. Coordinates outside the selected subproduct are actual pure coordinate words too.

For t∈C, define the actual half-word moment vector v(t) with coordinate t^z. It is a pure product, since the mixed-radix index z=∑_j z_j m_j is additive in its digits; its j-th factor is (1,t^{m_j},...,t^{(d_j−1)m_j}). Within the paired factor F, vectors (E-selector + scalar e-selector) with this same digit vector are genuine vectors, not tensor sums between factors.

Let A have dimension n=A_0 g, with A_0,g≥1. Use basis a_{ν,s}, 0≤ν<g, 0≤s<A_0. Let σ_0,...,σ_{q−1} be distinct nonzero complex numbers and extend periodically with period q.

First kill every outside physical coordinate word tensored with each A basis vector. For every z,ν,s use exactly one pure radial mark
  (e_z − σ_{z+s} E_z) ⊗ a_{ν,s}.
It is actual because e_z and E_z differ only in the coordinate of one physical factor. Quotienting these independent (M−q)n marks leaves the qn basis E_z⊗a_{ν,s}, with e_z⊗a_{ν,s} represented by σ_{z+s} E_z⊗a_{ν,s}.

For each ν and adjacent s,s+1, use q−1 additional genuine pure radial marks. Their W factor is the paired-selector choice corresponding to E(v(t))−σ_s^{-1} e(v(t)); their A factor is a_{ν,s}−t a_{ν,s+1}. This W factor is pure: in the paired physical factor its vector is the difference of two parallel coordinate blocks with the same moment coordinates, and all other factors are untouched. Here t runs over any q−1 distinct nonzero values.

After graph quotient the image is exactly
 Σ_{z=0}^{q−2} (1−σ_{z+s+1}/σ_s)t^{z+1}
     (E_{z+1}⊗a_{ν,s} − E_z⊗a_{ν,s+1}).
Both endpoint coefficients vanish: their exponents are s and q+s, which have σ_s by period q. Every displayed interior coefficient is nonzero. The (q−1)×(q−1) moment matrix in powers t^1,...,t^{q−1} is invertible. Thus these actual q−1 marks span all the indicated consecutive relations, even when z and z+1 differ by a mixed-radix carry in several factors. No individual carry vector is assumed itself pure.

The entire set of relations for fixed ν identifies all pairs (z,s) with common z+s. For each exponent, its allowed lattice positions lie on a connected chain, and every consecutive edge occurs exactly once. Hence these relations are independent, with count (q−1)(A_0−1). Summing ν, all old marks are independent. Their number is
   R=(M−q)n+(q−1)(n−g)=(M−1)n−(q−1)g.
Set H=(q−1)g. The actual quotient of W⊗A by their radial span is
   Q= C[t]_{< n+H},
with the surviving physical basis E_z⊗a_{ν,s} mapped to t^{ν+g(z+s)}. Every degree in [0,n+H−1] occurs. A itself is naturally C[t]_{<n}; a_{ν,s} corresponds to t^{ν+g s}. A genuine W pure label in the E-half has polynomial P(x) in x=t^g with coefficients a pure mixed-radix word; its projected A-fiber is precisely P(t^g) C[t]_{<n}. 

## 2. All signs for arbitrary packet size

Let B_0=q−1, let D have dimension m≥1, and fix α≥0 additional true pure W and D labels whose A-fibers are to be projected to Q⊗D. There is a genuine choice with image rank
   min( α n, m(n+H) ).
This maximum is also a nonempty Zariski-open condition on the true old radial marks and additional labels. The proof is direct.

For α≤m, use separate coordinate directions of D and any nonzero actual E-half W labels; each P(t^g) A has dimension n. Suppose α>m and set s_0=α−m. First use one label per coordinate b_i of D, with real nonzero distinct parameters λ_i that will be chosen below, and the W polynomial
   P_i(x)=1+(x/λ_i)+···+(x/λ_i)^{q−1}.
It is actual pure: in each mixed-radix factor choose the geometric list in powers λ_i^{-m_j}; multiplication enumerates every mixed-radix exponent exactly once. In residue ν, its projected fiber is P_i(x) C[x]_{<A_0}, of dimension A_0 inside C[x]_{<A_0+B_0}. Its annihilator quotient is evaluation at the B_0 distinct roots x=λ_i ω with ω a nontrivial q-th root of unity. Polynomial division proves this exactly, because P_i has degree B_0 and simple roots.

For each j=0,...,s_0−1 choose the E-half coordinate word of exponent c_j=(j A_0 mod q) and the genuine second label ∑_{i=1}^m λ_i^{Tj} b_i, with integer T>A_0+q. In each residue ν, the remaining projected columns are those indexed (j,a), 0≤a<A_0. On the quotient rows (i,ω) their exact entries are
   λ_i^{Tj+c_j+a} ω^{c_j+a}.
The exponents d_{j,a}=Tj+c_j+a are strictly increasing when columns are ordered first by j then by a. The residues c_j+a mod q equal j A_0+a mod q. In particular, every consecutive block of at most B_0 columns has distinct residues modulo q.

Let L=min(A_0 s_0,B_0 m). Use L consecutive columns (for definiteness the first L). Allocate L chosen rows across successive i groups: full B_0 groups, except at most one partial group. For each group, consider the consecutive block of columns allocated by the lexicographically largest monomial of λ_1,...,λ_m, prioritizing λ_1 and using exactly the chosen number of rows in that group. The first group must use the largest available d exponents, uniquely because they are strictly distinct; recursively every group receives a unique consecutive block. For a full group the character matrix ω^{c_j+a} on all nontrivial q-roots is invertible whenever its B_0 exponents are distinct modulo q. More generally any ≤B_0 distinct-residue columns are independent on all B_0 rows: the full q×q Fourier matrix is invertible, and its restriction omitting the trivial-root row has the unique linear relation proportional to the vector with all q coefficients equal. A proper subset of its columns therefore has no relation. For a partial group choose a row subset giving independent columns. This choice is made for the specified lex-leading column partition, before expanding the determinant.

The coefficient of the lexicographically largest λ monomial in this L×L determinant is, up to sign, the product of these nonzero Fourier determinants. Indeed each row in group i has λ_i raised to the d exponent of its assigned column, and the lex maximizing subsets are unique; the inner row permutations sum exactly to the local determinants. Thus the determinant is a nonzero polynomial. One can choose λ_i distinct and nonzero, even real positive, outside its zero set. The same matrix occurs in all g residues, so no independent inconsistent choices arise.

The first m private fibers contribute m n independent dimensions, and the extra projected rank is g L=min((α−m)n,mH). The sum equals min(α n,m(n+H)), as asserted. All new labels are genuine physical pure W labels and actual vectors in D, and common nonempty rank opens in their original parameter spaces follow from this one explicit construction.

## 3. Scope and relation to interior AOP

The shift here is H=(q−1)g, where q is the full selected half-subproduct dimension, not merely one plus its sum of degrees. The ratio H/n=(q−1)/A_0 can be as large as M/2−1 when the whole ambient W admits a doubled selected subproduct (all even-product W), and an analogous large selected subproduct exists in many odd-product W. This construction is stronger than using ordinary sum-of-degrees links, and its proof allows A_0=1 without any connectivity assumption involving multiple factors.

The theorem supplies exact projected mixed packet rank for all m,α at each displayed ratio. It does not itself prove the pure old target tangent ranks in a complementary B width, since the old radial span being independent does not establish independence or fullness of its full tangent system. Nor does it imply the complete proportional aspect interval for arbitrary n,H; the present n=A_0 g,H=(q−1)g restricts ratios. One must combine with separately proved exact old mixed/pure rank sign, and never equate projected packet rank with whole parent AOP without the actual induction bridge.

This manuscript is a new exact mathematical supplement, ready for independent audit. It claims no publication priority and no Lean validation.
