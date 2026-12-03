# Global normal-line theorem and two top rank plateaus (2026-12-03)
Target `Arxiv.0805.3777.isGenericRank_of_le_critical`. Independent paper proof, not a complete proof of the original conjecture and not a Lean-accepted result. Literature priority unverified. The prior global-grid-obstruction archive (PROOF.md, PENDING.md) motivates leaving block-supported configurations. Its quotient-by-W tangent map is used below, but no prior unverified local rank theorem is assumed. GitHub pause prioritized over conflicting periodic access clauses.

## Theorem
Let 5 <= a <= b, m=a-1, n=b-1, h=m+n, R=mn, K=h+1, and c >= 1. The sum of the tangent spaces at R general decomposable tensors in C^a⊗C^b⊗C^c has dimension exactly

    min(abc, R(a+b+c-2)).

In particular, for sorted critical formats b<=c<=mn, the conjectured generic rank holds whenever

    c(h+2) > (R-1)h.

The expected rank is R on the subinterval c(h+1)<=Rh, and R+1 otherwise. The R+1 case has a separate elementary tangent proof below (the exact critical endpoint is already known). All a,b in the theorem are arbitrary, not a congruence family. No claim that the original full conjecture is solved.

## 1. General Gale duality, no restrictions on c or divisibility
Let A,B be the first two vector spaces. Choose r pairs x_i,y_i with W=span(x_i⊗y_i) of dimension r. Let Q=(A⊗B)/W, K'=ab-r. Denote by D_i the image in Q of A⊗y_i+x_i⊗B and by N_i=D_i^⊥⊂Q*. Third-axis derivatives generate W⊗C. Modulo them the remaining derivative is

    T: ⊕ D_i → Q⊗C, (d_i) ↦ Σ d_i⊗z_i.

For generic pairs r<=mn+1, dim D_i=h. A witness for any fixed i is x_i,y_i first coordinate vectors and r-1 other distinct products in the complementary m×n rectangle; multiply the minors over i. For r<=mn+1, generic N_i therefore has dimension δ=K'-h=mn+1-r.

Suppose c<r. Let Z:C^r→C be the matrix with columns z_i, full row rank, and let G:C^k→C^r have image ker Z, k=r-c. Its i-th row is g_i∈(C^k)*. A tuple in ker T is uniquely represented by an element of Q⊗C^k, whose image under 1⊗G has i-th coordinate in D_i. Hence its defining equations are precisely n⊗g_i for n∈N_i. If E denotes their span in Q*⊗(C^k)*, then

    dim ker T = kK' - dim E,
    dim im T = rh - kK' + dim E.

Thus the expected tangent rank is equivalent to dim E=min(rδ,kK'). Every full-column-rank G is allowed: take Z to be the quotient by its image and choose coordinates. For c>=r choose independent z_i, giving dim im T=rh directly. This reduction works at all ranks with r<=mn+1 and is not a new independent-parameter assumption about the N_i. In particular the geometric obligation is to prove ranks of the actual normal spaces of common pairs.

For r=mn, δ=1. If the N_i lines are in full spark position (any K'=h+1 independent, and thus any smaller subset independent), the required rank is immediate. Partition the r indices into k nonempty groups with sizes as equal as possible. If r<=kK', each group has <=K' members; if r>=kK', each group has >=K' members. Set g_i to the standard coordinate covector of its group. Then E is a direct sum of group spans and has dimension min(r,kK'). The G matrix has full column rank. This also proves the analogous general conditional statement for δ>1 if sums of any s normal spaces have dimension min(sδ,K') and either r<=k floor(K'/δ) or r>=k ceil(K'/δ). The intermediate carry case for δ>1 is not solved. We now prove the required full spark for δ=1 without assuming independent normal lines.

## 2. Polynomial-factorization configuration for r=mn
Identify A with polynomials of degree <=m and B with polynomials of degree <=n. Choose distinct nodes α_1,...,α_m, β_1,...,β_n. Put X0=∏(z−α_i), Y0=∏(z−β_j), P=X0Y0. For any partition of the h nodes into sets of size m,n, take the pair of their monic root polynomials (x,y), so xy=P. Define h bilinear forms F_u(x,y)=x(u)y(u) for u a node. They are independent: multiplication A⊗B→C[z]_{<=h} is surjective (all monomials occur), and evaluation at h distinct nodes is onto. Their common kernel W0 has dimension ab−h=mn+1.

Write X_i=X0/(z−α_i) and Y_j=Y0/(z−β_j). The m+1 polynomials X0,X_i are a basis: their leading coefficients and evaluations at α_i separate them; likewise for Y0,Y_j. The base pair (X0,Y0) and all mn single swaps (replace α_i in the X roots by β_j and vice versa) form a basis of W0: the swapped product has a unique nonzero X_i⊗Y_j coefficient (α_i−β_j)(β_j−α_i), and no other mixed coefficient. These products are all in W0 and their number is its dimension.

Assign each β_j an owner o(j)∈{1,...,m}, cyclically, so each group G_i is nonempty and has size floor(n/m) or ceil(n/m). Delete from the above basis the n single swaps (o(j),j). Add n−1 double swaps: choose a tree on β indices with edges joining distinct owners. An explicit tree connects one vertex of owner 1 to every vertex outside owner 1, and connects the remaining vertices of owner 1 to a fixed vertex of owner 2. For an edge j,l swap α_{o(j)},α_{o(l)} with β_j,β_l. In the quotient by the retained base and single swaps, the double-swap product has exactly two nonzero coordinates, at the deleted swaps (o(j),j),(o(l),l). To see this, use the basis X0,X_i and evaluate at α_i, and the basis Y0,Y_j and evaluate at β_j: X mixed coefficients vanish outside the two swapped α's, Y mixed coefficients outside the two swapped β's. Cross edges between these two owners and β indices are not deleted. The n−1 two-coordinate vectors are independent by successively inspecting a leaf of the tree. Thus the new r=1+mn−n+n−1=mn products span a codimension-one subspace W⊂W0.

Let s_j be +1 for owner 1 and −1 otherwise, so along the chosen tree s_j+s_l=0. Define

    C_j = s_j/[X0'(α_{o(j)})Y0'(β_j)(α_{o(j)}−β_j)^2],
    L(x,y) = Σ_j C_j x(α_{o(j)}) y(β_j).

L vanishes on base and retained singles by their evaluations. On a double swap for edge j,l, only two terms remain. With i=o(j),k=o(l), direct substitution gives

    C_j x(α_i)y(β_j) = s_j (α_i−β_l)(α_k−β_j)/[(α_i−α_k)(β_j−β_l)],
    C_l x(α_k)y(β_l) = s_l (α_i−β_l)(α_k−β_j)/[(α_i−α_k)(β_j−β_l)].

The terms cancel. (Both formulas have the same sign; they follow by factoring the two swapped roots in the derivative product.) L is nonzero on each deleted single swap, so it is independent of the F_u. Consequently Q*=W^⊥ has basis F_u (h of them), L.

## 3. Normal lines of these actual rank-one points
At any partition pair, all h tangent derivatives of F_u are independent: for the m roots of x, y(u)≠0 and dF_u=y(u)dx(u); evaluation on variations dx of degree <=m at the m distinct roots is onto. For the n roots of y, the analogous statement holds on dy. All radial derivatives vanish. Therefore the tangent conditions impose exactly h independent equations on Q* (at most h since the radial line already lies in W), and each N_i is a line with unique generator L+Σ λ_u F_u. At the base L itself annihilates the tangent, since x(α_i)=y(β_j)=0. It suffices to show that differences of normal generators for retained singles and the base span the h-dimensional space of F_u.

At a retained single swap (k,l) with i=o(l)≠k, the only terms of dL that can be nonzero are C_l y(β_l)dx(α_i) and x(α_k)Σ_{j∈G_k} C_j dy(β_j). All those α_i are roots of x, β_j roots of y. Thus

    λ_{α_i} = −C_l y(β_l)/y(α_i),
    λ_{β_j} = −C_j x(α_k)/x(β_j) (j∈G_k),

and all other λ are zero. Scale the α_i column by X0'(α_i)Y0(α_i), the β_j column by X0(β_j)Y0'(β_j), and the row by 1/(β_l−α_k). For distinct nodes all scales are nonzero. The row now has precisely

    A_i coefficient: −s_l/[(α_i−β_l)(α_i−α_k)],
    B_j coefficient: +s_j/[(β_j−α_k)(β_j−β_l)] (j∈G_k).

These are the rows used in the next step.

## 4. A nonzero h×h minor for all m>=4,n>=m via paired-node limits
If n is even, pair all β indices into pairs of different owners. If odd, leave one index j* unpaired and pair all others. Existence: each original group has size <=ceil(n/m)<=floor(n/2) for m>=4,n>=m. Arrange active indices by owner in consecutive groups, pair the first half with the second half positionwise; same owner would require a consecutive group longer than half. Fix distinct limits for these pairs and any unpaired β, disjoint from the α's. For each pair, choose β_j=γ, β_l=γ+ε. Keep all α distinct and fixed. For ε nonzero sufficiently small all nodes are distinct.

For a pair j,l of distinct owners, take the row (o(j),l), scale by ε. Its limit has exactly one nonzero entry in column B_j: the factor β_j−β_l has a simple zero, while all other denominators in that row are nonzero at the limit. The symmetric row (o(l),j) isolates B_l. These rows give one pivot for every paired β coordinate.

For each α_i, choose l∈G_i and k≠i, k≠owner(mate(l)) if l is paired, and k≠owner(j*) in the odd case. There are at most three excluded owners and m>=4, so such k exists. The row (k,l) has no pole and a nonzero A_i coefficient, no other α coefficient, and no unpaired β coefficient. After the pair pivots are eliminated, these rows form a diagonal nonsingular α block. The selected rows are distinct because their l have different owners, and none is a paired pivot row.

For odd n it remains to find one row with nonzero B_{j*}. Put k=owner(j*). Choose l outside G_k whose mate is not in G_k. Such l exists because otherwise n−|G_k| outside vertices would need distinct partners among |G_k|−1 paired vertices inside, contradicting |G_k|<=floor(n/2). The row (k,l) has no pole and its B_{j*} coefficient is nonzero. It is different from all previous α rows, for which k was forbidden. After the paired and α pivots this is the final pivot.

The resulting h×h minor of the rescaled matrix has a nonzero limit. Thus the rational-function minor is nonzero and some distinct-node choice over C realizes rank h. The use of colliding nodes only proves nonvanishing; the actual factors used in the tangent theorem have distinct nodes. This proves that at the explicit r-point configuration the normal lines span Q*.

## 5. From span to full spark, and to the original rank
The parameter space of all r ordered pairs (x_i,y_i) is an irreducible affine space. On the nonempty open set where W has dimension r and all normals are lines, the property that a specified K'=h+1 of those lines are independent is open (express via kernel bases and nonzero minors on coordinate charts). We just proved it for some K' labels, and permutation symmetry supplies a nonempty open for every K'-subset. The intersection of finitely many nonempty opens is nonempty. Since r=mn>=h+1 when m,n>=4, all smaller subsets are also independent there. This is the full spark property needed in section 1. It is a generic property, not an assumption that the normals at the particular factorization configuration are already full spark.

Use section 1 to choose Z. For c<r, dim im T=rh−kK'+min(r,kK')=min(rh,cK'); for c>=r the same holds because h<K' and c>=r. Adding dim(W⊗C)=rc gives min(r(h+c),abc). This is the theorem. At r=R+1=mn+1 the same factorization basis of W0 gives all N_i=0, or use the generic dimension witness in section 1; hence for any c<=R+1 with full-rank Z the quotient is fully spanned. If r=ceil(abc/(h+c)) and c(h+2)>(R−1)h, arithmetic gives r∈{R,R+1} in the critical range c<=R. More explicitly r=R when c(h+1)<=Rh, and r=R+1 otherwise. Full derivative implies dominance of the rank-r parametrization over C, whose constructible image contains a nonempty Zariski open subset. The dimension bound for r−1 terms excludes them on another nonempty open subset. Their intersection gives exact generic rank, not only a border-rank upper bound.

## 6. Alternative Fourier strategy, investigated but not assumed
For any r>=c, let ζ be a primitive r-th root of unity and use r decomposable triples indexed by j=0,...,r−1, factors with coordinates ζ^{j α_i},ζ^{j β_l},ζ^{j γ_k}. The tangent annihilator equations, Fourier transformed in j, split by total residue α_i+β_l+γ_k mod r. In each residue, the equations are the vertex-edge incidence matrix of a tripartite hypergraph (one hyperedge per tensor coordinate). Full rank iff every such incidence matrix has independent columns. Choose α_i=i (0<=i<a), β_l=a l (0<=l<b), and γ_k the balanced set {j : floor((j+1)c/r)>floor(jc/r)}. The pair sums are exactly 0,...,ab−1, so for a fixed total residue the number of hyperedges is c floor(ab/r) plus the number of γ in a cyclic interval of length ab mod r. Balanced differences imply this is floor(abc/r) or ceil(abc/r), since the interval count telescopes across a periodic extension. Thus all residue blocks satisfy the necessary budget if r is expected rank. HOWEVER this does not imply incidence independence. `fourier_trial.log` shows substantial defects in all 16 tested formats for this specific choice, including slack-one targets. A new perturbation or different label construction is required; no general solution is claimed by this method.

## 7. Executed checks and remaining work
- `pair_limit.py`: exact rational pivot checks for all 1728 pairs 4<=m<=30, m<=n<=80; checks the constructive collision limit. Mathematical proof is section 4, not a finite extrapolation.
- `boundary.py`: independently derives normal coefficients by root interpolation. Early m=2 examples in `initial_boundary.log` are rank deficient; they are outside the new theorem. m=3,n=3 singles alone leave one direction, but doubles recover it. The proof intentionally uses m>=4; smaller formats are not needed for this result.
- `replay.py`: literal polynomial coefficient products and tensor derivative columns, independent of the explicit normal formulas. 70 configurations across GF(1009), GF(1013) confirm rank W=mn, all normals are lines and their span is h+1. Another 108 Gale dimension comparisons use actual randomly chosen pairs and actual nullspaces of Z; all reach the expected rank for the tested c. Six full unprojected Jacobian ranks are independently computed (both fields for 5×5×13, 5×6×18, 6×6×22). No floating point in any rank calculation. See logs for exact dimensions and seeds. These tests are not claimed as literature-novel individual formats.
- `ResearchVerification/Friedland/GlobalNormalLine.lean`: candidate arithmetic and grouped linear recovery, not the geometry. Lean/Lake/Elan missing locally, exit 127, no compile or checker or axiom audit. No official one-file submission.
- Next obligation for arbitrary r: δ=mn+1-r>=2, prove uniform rank of actual N_i⊗g_i, including integer carry not captured by grouped construction. The full-spark argument for lines does not automatically apply to subspaces. The balanced slack-one near-square infinite family from the previous report is outside these high-rank plateaus for large parameters; no all-family proof. No remote ledger read or write, no CI verification, no GitHub mutation in this run. Prior archives remain unchanged.

Sources: Friedland, arXiv:0805.3777 https://arxiv.org/abs/0805.3777 ; formal target and known critical case https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ (public documentation checked, exact target excludes a=3 odd squares); related known work Abo–Ottaviani–Peterson https://arxiv.org/abs/math/0607191 . No claim of research priority. Previous local archive FRIEDLAND_GLOBAL_GRID_OBSTRUCTION_20261203.zip.

## 8. General sum-rank bound for δ>=1 (not enough for full conjecture)
Let r<=R=mn and r>=1, fix generic r pairs and a nonempty label set S of size s. Put U=Σ_{i∈S} N_i⊂W_r^⊥, d=dim U. Extend by R−r generic rank-one pairs. The resulting R configuration can be chosen in the full-spark open set by the preceding theorem, for generic initial pairs. Restricting W_r^⊥ to vanish on the additional pairs cuts U by min(d,R−r) independent equations: evaluation at rank-one vectors spans U* (rank-one tensors span A⊗B), so maximal possible rank is attained generically by successive choices. The normal lines N_i^R are contained in U∩W_R^⊥ for i∈S. They span min(s,h+1), by full spark. Therefore

    max(0,d−(R−r)) >= min(s,h+1),
    d >= (R−r)+min(s,h+1)=δ−1+min(s,h+1).

This holds for every nonempty S generically (finite intersection). It gives full sum for s>=h+1, but is not the stronger formula min(sδ,K') in general. In particular it does not establish independence of the actual weighted N_i⊗g_i at expected rank. This is a bridge to arbitrary δ, not a claim to have solved it.
