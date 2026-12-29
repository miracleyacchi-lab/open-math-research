# Exact rank at the product of grid axes, with arbitrary last two dimensions

A direct coordinate-slice specialization of Terracini's lemma, characteristic zero. It is closely in the spirit of the splitting induction of Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191 (check exact bibliographic version in literature review). No priority claim is made; this elementary rank family is likely already implicit in known induction. This note gives the full explicit marks, local quotient proof and a reusable neighboring-rank test.

## 1. Full product-rank theorem

Let p≥1, all grid vector dimensions n_1,...,n_p≥2, and let b,d≥2 be the dimensions of two other factors. Write M=product n_i, T=sum(n_i−1). Let V=⊗_{a=1}^p C^{n_a}, A=C^b, B=C^d. Index the standard coordinate basis E_i of V by the product grid. For every grid cell i take exactly one ACTUAL marked pure vector

Z_i=E_i⊗w_i⊗z_i, with w_i∈A\{0}, z_i∈B\{0}.

The affine tangent space at Z_i is the sum obtained by varying one factor at a time. Its components in the direct-sum decomposition V⊗A⊗B=⊕_j E_j⊗A⊗B are precisely:
- at cell i, the full matrix rank-one tangent w_i⊗B + A⊗z_i;
- at cells j differing from i in exactly one grid coordinate, the simple line span(w_i⊗z_i);
- at all other cells zero.

Indeed variation along a grid factor spans each basis-direction change separately, including its component at the own cell already in the own tangent. Variations in A or B stay at the own cell. Thus the total marked tangent sum is the DIRECT SUM of the local subspaces over all grid cells. At cell j the own tangent is present and its quotient is canonically

(A/span w_j)⊗(B/span z_j),

of dimension (b−1)(d−1). Exactly T grid labels are Hamming-distance-one neighbors of j, each supplying an independent variable pair w_i,z_i and the corresponding simple pure line in this quotient. For this fixed j, choose any nonzero w_j,z_j and choose enough neighbor images to be distinct coordinate tensor-basis vectors of the quotient (lift to nonzero actual vectors), showing the local quotient span can have dimension min(T,(b−1)(d−1)). Others may be arbitrary nonzero marks. Its maximal-rank condition is a nonempty algebraic open in the common affine mark parameter space, by a nonzero tangent minor. Do this separately for each j and intersect the finitely many nonempty opens in the irreducible common tuple of all w_i,z_i; also require every factor vector nonzero. Hence all local maxima occur simultaneously at one genuine marked pure-vector tuple. No varying marks depending on which tensor to span, no zero last-factor direction.

The total affine tangent sum at these M marks therefore has dimension

M [b+d−1 + min(T,(b−1)(d−1))]
= min(M b d, M (T+b+d−1)).

This is exactly the expected affine tangent dimension; Terracini gives expected secant dimension at rank M for **every** b,d≥2, arbitrary p and n_i. In particular, if (b−1)(d−1)=T then this is the perfect critical rank (M*(T+b+d−1)=M b d) and all secants of the entire format have expected dimension by deleting/adding tangent summands. This includes b=2,d=T+1 as well as all other integer factorizations of T+0=(b−1)(d−1). No near-unbalanced hypothesis is needed.

## 2. Exact coordinate-occupancy profile at any rank

More generally assign m_i≥0 actual marked pure vectors of the form E_i⊗w_{i,k}⊗z_{i,k} at each grid cell, with total rank r=sum m_i. All factors nonzero. At cell j the own tangent contribution is exactly

W_j⊗B + A⊗Z_j,

where W_j=span of the m_j own w-vectors and Z_j=span of its m_j own z-vectors. Generically dim(W_j)=min(m_j,b), dim(Z_j)=min(m_j,d). Its quotient dimension is precisely

Q_j=(b−min(m_j,b))(d−min(m_j,d)).

Every marked label at a neighboring cell contributes one simple line in that same quotient. There are F_j=sum_{i neighbor j} m_i such lines. For fixed cell j, choose generic independent own span vectors and choose neighboring quotient images to span min(F_j,Q_j) coordinate basis directions. Thus the local rank is bd−Q_j+min(F_j,Q_j), with a nonempty rank minor open. As before all local maxima and all maximal own-vector spans hold on one common genuine mark tuple by irreducible open intersection. Therefore the exact maximal rank achieved by this occupancy construction is

R_occ = Σ_j [bd−max(0,Q_j−F_j)].

This is an actual rank witness computable by integer local occupancies. It is not necessarily the true generic rank if it is below expectation (may need mark deformation). It follows directly from actual product geometry rather than abstract normal placement.

For subabundant r, a sufficient occupancy criterion is to use only m_i=0 or1, because multiple own matrix-rank tangent marks incur the usual overlap. Then the sum of all local potential dimensions is exactly r(T+b+d−1); it attains this expected value if every occupied cell has F_j≤(b−1)(d−1) and every empty cell has F_j≤bd. For superabundant r, any nonnegative integer occupancy yields a filling witness if F_j≥Q_j at every cell. Adding occupancy therefore gives a rigorous neighborhood covering test with the actual matrix tangent quotient dimensions. In particular, if T≥bd, remove a single mark from the full grid: the empty cell gets T simple arms, enough to span bd; every occupied cell has at least T−1 neighbor arms ≥(b−1)(d−1), so the rank M−1 secant already fills. More generally a removed set is allowed if every empty cell has at least bd occupied neighbors and every occupied cell has at least (b−1)(d−1) occupied neighbors.

The rank M theorem immediately proves all secants in every perfect grid format above, and one exact critical sign whenever M is a nonperfect critical endpoint. For neighboring ranks not covered by the occupancy inequalities we must not infer rank from the grid model alone.

## 3. Explicit obstruction to a naive extra-mark perturbation and next target

A useful check against overclaim: take two grid factors of dimensions 2,v, binary last-one factor b=2, last d=v+2. Then T=v, M=2v, (b−1)(d−1)=v+1=T+1. The full M-mark grid construction is subabundant with a one-dimensional residual per cell. At a cell (a,b') its residual functional can be written α_ab'⊗g_ab', where α annihilates w_ab' and g annihilates the d−1=T+1 last-direction vectors indexed by the cell and all its grid neighbors. In particular g_ab' annihilates the v-dimensional last-direction marked span of its entire row a; hence all g from one row span at most d−v=2 directions, and from both rows at most 4. Adding one extra generic pure mark WITHOUT deforming the existing M grid tuple has quotient tangent rank at most (T+1) from its grid-factor tangent variations, plus 4 from its last-factor variations, plus 1 additional binary direction (the other binary direction already shares its own value), hence at most v+6. For v>6 this cannot fill the 2v-dimensional residual. Thus a naive extra-mark method on the rigid grid cannot prove that adjoining critical upper-side rank; a genuine deformation of the grid marks or another specialization is necessary. This obstruction does not imply any actual defect of the general format. The neighboring rank M−1 in format (2,v,2,v) is in fact the well-known exceptional family (2,2,v,v), so a universal grid-neighbor repair would also be false.

This makes the local-occupancy theorem a sound basis for exact new constructions and future deformations, but not an AOP proof in isolation.

## Addendum: mixed occupancy via q-ary coloring, exact new perfect families (no near-unbalanced assumption)

The grid argument works with any fixed local core Segre, not only two remaining factors: let its ambient vector dimension V and affine tangent dimension per mark D be given. If τ(s) denotes the generic rank of s local core tangent spaces, then for occupancies s_j the exact rank of the coordinate-grid specialization is

Σ_j min(V, τ(s_j)+Σ_{i neighbor j} s_i).

Proof: at cell j own labels give generic τ(s_j) tangent dimension, each neighboring label one simple pure core line. Because pure core marks span the entire core ambient space, foreign simple lines can be chosen one by one independent modulo the own tangent span until fill; their rank-maximal open and all own-rank opens intersect over the common tuple as before. Every marked factor nonzero. In particular uniform s gives expected rank at r=M s whenever the core rank s is expected.

For an explicit mixed occupancy, take p grid axes of vector dimension q≥2, M=q^p, T=p(q−1). Leave any core for which s and s+1 local ranks have expected affine dimension (s=0 always allowed). Suppose there are integers k,a with 1≤k≤p,1≤a<q and

q k=D+T,   V=(s+a/q)(D+T).

Color each grid cell by the sum modulo q of its first k grid coordinates, choosing any a of the q colors high. Assign s+1 labels to high cells, s labels to the others. The coloring has exactly a q^{p−1} high cells. A high cell has (p−k)(q−1)+(a−1)k high neighbors: changes outside the selected k coordinates preserve color, changes inside can reach precisely the other a−1 high colors. A low cell has a k high neighbors (none from outside-selected changes). Therefore the local total potential dimension above the uniform s(D+T) baseline is D+(p−k)(q−1)+(a−1)k at a high cell and a k at a low cell. These are equal to each other by qk=D+T, and equal to V−s(D+T). In particular own core tangent counts do not exceed V (they are part of that local total), so the expected local rank formulas are applicable. The actual rank is full at every grid cell by the local quotient proof. Total mark count is exactly q^p(s+a/q), and total tangent source dimension equals M V by the second displayed equality. This is a genuine perfect complete Segre format with all secants expected by tangent monotonicity.

For instance s=0, any fixed core with ambient V and D, choose 1≤a<q dividing V, k=V/a≥D, and integer p=(q k−D)/(q−1) (equivalent congruence k−D divisible q−1). Then p≥k and all the conditions hold. In particular for q=2,a=1,p=2V−D, every such core yields a perfect format with that many binary grid axes, rank 2^(p−1). For a two-factor core b,d≥2, D=b+d−1, V=bd, these are explicit all-rank families even though the perfect threshold can be huge. No priority claim; this is a color-balanced application of the exact coordinate-grid/AOP splitting argument, not a solution for arbitrary p or arbitrary formats.