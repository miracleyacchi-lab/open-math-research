# Full projected high rectangle near a saturated owner count

Status: standalone exact mathematical lemma and application to the high-complement witness of the nested Euclidean forest. Does not by itself close the low quotient construction or any new full rank format.

## Lemma

Let V=U⊗A⊗B, dim U=2, dim A=a, dim B=b. Fix h actual pure points p_i=u_i⊗a_i⊗b_i, 1≤i≤h, with mutually independent a_i and b_i and pairwise distinct projective binary lines u_i. Set T equal to their actual affine tangent sum. Suppose h≤min(a,b), h≥2(a−h), and h≥2(b−h). Then for generic h-dimensional subspaces A'⊂A,B'⊂B,
  T + U⊗A'⊗B' = V.
In particular, the pure rank-one products in the true rectangle U×A'×B' span all V/T. The rectangle itself may be much smaller than V but its projection has full span.

Proof. Write A=A_H⊕A_o, B=B_H⊕B_o, A_H=span a_i, B_H=span b_i. Let s=a−h,t=b−h. T contains the entire U⊗A_H⊗B_H rectangle, because diagonal binary tangent vectors and off-diagonal pairs of distinct binary lines span each coordinate cell. At outside-A row directions and B_H index j it contains u_j⊗A_o⊗b_j; at A_H index i and outside-B columns it contains u_i⊗a_i⊗B_o. Thus any F∈T^⊥ is identically zero on the high-high rectangle, has values
  F(−,x,b_j)=X_j(x) ℓ_j, x∈A_o,
  F(−,a_i,y)=Y_i(y) ℓ_i, y∈B_o,
  F(−,x,y)=Z(x,y)∈U* for x∈A_o,y∈B_o,
where ℓ_i is any nonzero covector annihilating u_i; the lines ℓ_i are pairwise distinct, X_j∈A_o*, Y_i∈B_o*, Z bilinear.

Take A' as graph of φ:A_H→A_o, B' as graph of ψ:B_H→B_o. Write φ_i=φ(a_i), ψ_j=ψ(b_j). Annihilation of their full rectangle is precisely
  X_j(φ_i) ℓ_j + Y_i(ψ_j) ℓ_i + Z(φ_i,ψ_j)=0
for all i,j.
Choose φ_i by taking TWO copies of every fixed outside basis x_α (possible h≥2s), all surplus φ_i zero. Choose ψ_j similarly two copies of every outside basis y_β, surplus zero (h≥2t).

For each pair i,i' whose φ values equal x_α, subtract their equations for fixed arbitrary j. The first and third terms cancel, yielding Y_i(ψ_j)ℓ_i=Y_i'(ψ_j)ℓ_i'. Distinct lines force both scalar evaluations zero. Because ψ_j span B_o, Y_i=Y_i'=0. Any surplus index i with φ_i=0 has equation Y_i(ψ_j)ℓ_i=0, so also Y_i=0. This proof still works when s=0 (all i surplus), and when t=0 Y_i zero tautologically.

With all Y_i zero, subtract equations for j,j' with same ψ_j=y_β: X_j(φ_i)ℓ_j=X_j'(φ_i)ℓ_j', forcing X_j=X_j'=0 by distinct lines and spanning φ_i. For surplus ψ_j=0 the equation forces X_j=0 separately. Finally Z vanishes on each basis pair by the displayed equation. Thus F=0. If s=0 or t=0 the corresponding X,Y,Z terms vanish as appropriate. This proves the claimed span at explicit graph choices. Full span is an open-rank condition in the irreducible product of Grassmannian charts, so generic A',B' have it.

## Consequence for actual constrained high-owner and private-radial complement tests

In a local collection of m high groups each with h actual owners, consider the irreducible parameter product whose group i consists of true owner A/B bases defining its rectangle and κ designated actual private simple labels freely chosen within that same rectangle. Assume all these labels distinct across groups, and distinct from the owner labels of other groups and the tested low (same actual global label-count gate as the forest proof). Fix any tested high T_i at its explicit diagonal independent owner geometry. For every other high j, choose its generic h-dimensional A_j,B_j so its rectangle projects onto all V/T_i by the lemma. Within that rectangle the actual h owner marks and κ labels can be independently chosen; the owner independence conditions for A coordinates, B coordinates, and distinct binary lines are nonempty opens and do not conflict with the full-span rectangle projection. Indeed all h+κ freely variable simple labels in that fixed rectangle have projections whose linear span is V/T_i. Choose any required total not exceeding dim V/T_i successively independent, then intersect with the owner-basis opens. More precisely, all h+κ labels from each other high must be included in the count; if their combined number is ≤dim V/T_i, all can be chosen independently across the chosen rectangles because each rectangle's projected pure factors span that full quotient. Any unrestricted labels outside the tested high may then extend the independent list by the same actual pure spanning argument.

This proves the tested high's penultimate rank after omitting its own κ private labels in the same constrained rectangle/owner parameter product, with only an actual count gate. The own high private labels lie in T_i. Repeat one tested i at a time and intersect finite nonempty rank opens on the same product; their special coordinate witnesses need not coexist. Thus every required penultimate rank in Sections 3 and 5 of AOP-LoneBinary-NestedEuclideanForest-ActualTerminalExteriorSpan.md can instead use this lemma whenever h≥2 max(a−h,b−h). The earlier auxiliary common-spare gate C0=2uw≥J²(h+κ) is unnecessary in precisely this regime. All OTHER forest gates (actual low rank, independent physical coefficient pivots, label assignment/counts, terminal exterior rank, numerical signs) remain unchanged and must be checked. No claim that h≥2max(...) implies them.

## Motivation: narrow final axis

For format (2,d,n,n) with d→∞ and d=o(n), choose the actual last grouped dimension d, base (2,n,n), S=2n−1. Critical r≈2n² d/(2n+d−1), hence k≈n−d/2 and h≈n, spare n−h≈d/2. The new full rectangle projection holds eventually regardless of d²/n (including d≪√n), unlike the previous C0≥J²(h+κ) sufficient high-complement witness. This eliminates a real obstruction to applying the forest with a submacro last axis. However the available number of low reserved rows and columns is O(d), while some residual capacities are O(n); its terminal and pivot color geometry needs separate work. When the two macro widths are materially unequal, k may exceed their minimum if the narrow axis is grouped last, so this observation is not an arbitrary two-macro theorem.