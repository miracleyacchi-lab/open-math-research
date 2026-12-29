# Three-factor a3 expected rank at every integer Gale-degree ratio

30 December 2026 JST. New actual tangent rank theorem for arbitrary integers, using the approved exact conic Gale reduction `AOP-2-A3-General-Conic-Gale-Exact-Overlapping-Divided-Difference-Reduction.md`. Independent review of this new theorem pending. No numerical rank experiments. All overlapping label coordinates retained.

## 1. Statement

Let b,c,r positive integers with b,c≤r≤2b,2c. Set p=r-b, q=r-c, u=2b-r, v=2c-r. Assume u>0 and
    p=k u
for an integer k≥1. (The symmetric theorem holds by exchanging b,c.) Then the genuine tangent span for r generic pure points in C³⊗C^b⊗C^c has the expected dimension min(3bc,r(b+c+1)). No further condition on c beyond the displayed range. The case q=0 works with empty matrices. In particular, actual perfect rank integer rays identified in §5 do not require prior rectangular a3 perfect seeds.

By the earlier exact criterion, it suffices to realize actual X,Y, distinct t_i, Q_i with the required ranks, for which the combined map M on U⊗V has rank min(uv,r+pq), where M=(literal diagonal, L) and L=Xᵀ(C⊙S)Y. We now produce that witness.

## 2. Disjoint X groups and concatenated pole maps

Since r=u+2p=(2k+1)u, partition all r physical labels into u groups I_g of size 2k+1. For each g use one label f_g as its free label, and the other 2k as its k distinct pivot pairs. Take the two-pivot X chart of the prior reduction with x_{f_g,a}=1 if a's pivot pair belongs to I_g, otherwise 0. Thus U has one basis vector U_g supported in I_g, and its entries on every label of I_g are nonzero (the free entry is1, the pivot entries are nonzero ratios of distinct differences). The required rank [X,DX]=2p holds on this exact chart and primal A columns are nonzero as previously proved.

Choose k pairwise distinct pole nodes ζ_1,...,ζ_k not among the pairwise distinct t_i, and write D_j=diag(1/(t_i-ζ_j)). Put
    A_j=Xᵀ D_j U,  B_j=Yᵀ D_j V,
using basis matrices U,V for their true Gale subspaces. The rational values Q_i=Σ_{j=1}^k 1/(t_i-ζ_j) yield C_{ih}=-Σ_j 1/[(t_i-ζ_j)(t_h-ζ_j)] (including a legal derivative choice on the diagonal). Therefore
    L=-Σ_{j=1}^k A_j⊗B_j
on U⊗V, up to the chosen row/column tensor-index ordering. The diagonal constraint remains literal. No arbitrary independent A_j/B_j choices are made.

The horizontal concatenation A_*=[A_1 ... A_k] maps U^⊕k isomorphically onto C^p. To see this, rearrange by the disjoint groups I_g. It becomes a block diagonal family of k×k matrices, rows indexed by the k pivot pairs within one group and columns by ζ_j. In row a with pivots i_a,j_a and common free f=f_g, the corresponding entry equals a fixed nonzero factor (t_f-t_i)(t_f-t_j) times
    1/[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)(t_f-ζ_j)].
This follows from the two-pivot interpolation subtraction, i.e. the second divided difference of 1/(t-ζ). (The sign for order2 is positive.) As functions of ζ, the k row functions are linearly independent: each has a private simple pole at t_{i_a} at which no other row has a pole. Thus k generic evaluation nodes give nonzero determinant. Explicitly one may bring ζ_j toward the first pivot of each row in that single group, giving diagonal leading poles. For all groups simultaneously, each determinant is a nonzero rational function on the same irreducible ζ parameter space (with fixed distinct t). A finite intersection of their nonempty opens, and of the distinctness/avoidance opens, is nonempty. We do not impose distinct physical label sets between X and Y.

Since A_* is an isomorphism, invert it in the first tensor factor. The summands of L then land in the separate pole-index copies of U⊗C^q, and
    ker L = U⊗V',
    V' = V ∩ ⋂_{j=1}^k ker(Yᵀ D_j).
This follows exactly by simultaneous vanishing of (id_U⊗B_j)S. There is no rank assertion from a sum of unrelated matrix images.

## 3. Actual Y choice makes the coupled residual full-spark

Take the true Y matrix with q columns indexed h=0,...,q-1:
    Y_{i,h}=t_i^{(k+2)h}.
For generic distinct t, the 2q columns of [Y,DY] are independent, since they have the distinct exponents (k+2)h and (k+2)h+1. A 2q-square evaluation determinant on distinct node variables is a nonzero polynomial: its determinant expansion has distinct monomials by exponent permutation. This proves such a t open, since 2q≤r. Y has rank q. A full-row-rank primal B with kernel span Y has nonzero columns for generic t: for each i, deletion of row i from Y still has rank q (when q≤r-1), by the same distinct-monomial determinant argument. Thus no coordinate vector e_i is in span Y, equivalently the i-th coordinate functional on ker Yᵀ is not identically zero. q=0 immediate. All these conditions on t and the earlier generic common ζ choices are compatible; no independent physical t sets for the two charts.

Let P(z)=∏_{j=1}^k (z-ζ_j). The k+2 rational functions
    1, z, 1/(z-ζ_1), ..., 1/(z-ζ_k)
become a basis of polynomials of degree ≤k+1 after multiplying by P(z): P,zP give degrees k,k+1, and the polynomials P/(z-ζ_j) form a basis of degree ≤k-1 by evaluating at the distinct ζ_j. Consequently the joint orthogonality conditions defining V' are exactly orthogonality to all r-coordinate evaluation vectors
    (t_i^d/P(t_i))_i,   d=0,...,(k+2)q-1.
Indeed each Y exponent multiplies the entire rational-function basis, covering consecutive degree intervals of length k+2 with no gap. This is the literal stacked Yᵀ,YᵀD,YᵀD_j system, with same physical t and ζ as §2.

Thus dim V'=d'=max(0,r-(k+2)q)=max(0,v-kq), using the ordinary Vandermonde rank at distinct t. Moreover V' is full-spark in the coordinate-projection sense: restriction to ANY subset J of m coordinate positions has rank min(m,d'). For m≤d' and d'>0, a linear relation among those coordinate restrictions would give a nonzero vector supported on J in (V')⊥. Such a vector has form (f(t_i)/P(t_i)) with deg f<(k+2)q = r-d'. Vanishing on the complement, at at least r-d' distinct nodes, forces f=0. Hence restriction is surjective for every m≤d'. For m>d', injectivity follows by taking a d'-subset. If d'=0 or q=0 the statement follows directly. This is an actual generalized Reed-Solomon dual argument, not generic abstract subspace positions.

## 4. Literal diagonal on the actual L-kernel

On ker L=U⊗V', write S=Σ_g U_g⊗v_g with each v_g∈V' independent. Since I_g partition physical labels and U_g is nonzero on every label in I_g, the diagonal map in these coordinates is exactly the direct sum of coordinate restrictions v_g|_{I_g} multiplied by nonzero scalars. Therefore
    rank(diag | ker L) = u·min(2k+1,d')=min(r,u d').
If v≥kq then dim ker L=u(v-kq), and rank L=uv-u(v-kq)=u kq=pq. It follows that
    rank M=pq+min(r,uv-pq)=min(uv,pq+r).
If v<kq then V'=0 and L is already injective, so the same combined rank identity holds (uv<pq). Equality v=kq is included either way. This proves the exact sufficiency criterion, giving actual expected tangent rank by the augmentation/ε argument; no generic-rank extrapolation from approximate or separately generic factors.

## 5. True perfect a3 seeds and affine-ray consequence

Let k≥1 fixed and n any positive integer, set b=(k+1)n, r=(2k+1)n. Then p=k n, u=n. For true perfect expected rank solve
    r(b+c+1)=3bc
to obtain
    c=(2k+1)(b+1)/(k+2).
This is a fixed affine ray c=ρ(b+1) with ρ=(2k+1)/(k+2), strictly 1<ρ<2 for k≥2; k=1 gives ρ=1 (not a strict far-affine ray). For sufficiently large n satisfying the integer c congruence, b≤c≤r and r≤2b,2c hold; at these exact perfect points the theorem proves full and independent, hence every rank expected (delete/append tangents).

Write the reduced slope parameter ell=(1+ρ)/(2-ρ) = k+1, so the earlier universal variable two-slot packet (approved three-axis/binary lift) and affine seed bridge apply to these a3 slopes, with first core dimension M=3 and d=1. The congruence (k+2)|(2k+1)((k+1)n+1) has infinitely many n because gcd(k+1,k+2)=1. ALL sufficiently large compatible n are actual perfect seeds by the above; in particular two consecutive compatible n exist, supplying the affine-ray bridge's exact arithmetic for perfect cases and one seed for both nonperfect adjacent critical ranks. Hence for every fixed k≥2, all sufficiently large integer pairs on c=(2k+1)(b+1)/(k+2) have both critical ranks expected, thus all ranks. Use the exact source `AOP-2-VariablePacket-AffineRationalRays-ExactBothRanks-SeedBridge.md` with its universal packet patch, not an interval claim. Apart from these slopes, theorem applies directly at ANY r satisfying its stated divisibility and dimension gates, not only perfect r.

Nonintegral p/u remains outside this new construction. No claim for arbitrary a3 aspect, other first-axis dimensions, or complete AOP. This is genuine new exact rank for the stated family, not a finite gap scan.
