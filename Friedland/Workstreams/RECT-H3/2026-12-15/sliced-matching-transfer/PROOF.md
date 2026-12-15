# Rectangular H3: coupled slices by a matching degeneration

Target `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. This is a uniform **partial paper proof**, not a proof for every H3 triple, a Lean check, or a submission. In particular it closes the entire perfect family `(m²,m²,2(m−1)(m²−1))` for every integer m≥3, including the odd-m stress family where independent marked blocks along every axis fail.

## Theorem (with optional extra arms)

Work over C, with dimensions A,B,C in any order. Let K≥2 and T≥0 be integers. Use AK full tangent spaces to the Segre cone and T extra first-axis arms (spaces X⊗y⊗z). Write
```
r = AK+T,   s = B−K,   J = K(K−1),
F = (B−K)(C−K) − (r−K).
```
The full tangents and arms generically span if K≤min(B,C) and any of the following holds:
1. F≤0.
2. F≤J and B,C≥2K, A≥2.
3. F≤J, 2≤s≤K, and q=ceil((K−1)/(s−1)) satisfies q≤A−1 and (q+1)K≤C.

The dimension-budget condition F≤J is equivalent to r+K(B+C−2)≥BC. Treating the T extra labels as full tangents only helps. The theorem may also be applied with B and C exchanged. Nothing is assumed about the already established H2 statements.

## 1. Exact first-order reduction

Put K full points in each of the A first-axis slices, with x_it=e_i. Denote by Y_i and Z_i their K-dimensional factor spans. Put P=span of all r diagonal pair tensors p_it=y_it⊗z_it and of the T extra pairs in Y⊗Z. First-axis arms fill X⊗P, also after perturbing x_it. Quotient by it. For the remaining second- and third-axis arms use the spaces of matrix tangent vectors
```
T_it = (y_it⊗Z + Y⊗z_it) / C p_it
```
as domains. At the unperturbed point the cokernel on slice j is
```
C_j = M_j / projected P,    M_j=(Y/Y_j)⊗(Z/Z_j).
```
The other r−K diagonal pairs project to freely generic rank-one tensors of M_j, independently up to the ambient dimension, since such tensors span. This single-receiver condition is nonempty open, hence holds simultaneously for every receiver. In particular C_j has dimension max(0,F), proving case 1.

For each donor i, the K(K−1) ordered crosses t≠u give independent relations U_i in the unperturbed kernel: place y_it⊗z_iu in tangent t, its negative in tangent u. Indeed the K factors in each axis of i are independent; in tangent t the terms on its row are independent modulo the center, and likewise in its column, with disjoint row and column directions. It suffices to use only these relations, even if the kernel is larger. Perturb actual common first factors to
```
x_it = e_i + ε Σ_(j≠i) d_ji,t e_j .
```
The first-order map from U_i to C_j has the column
```
(d_ji,t−d_ji,u) · [y_it⊗z_iu] .
```
This follows by evaluating the two components of the signed relation and quotienting by the image at ε=0. Surjectivity of the first-order map to ⊕ C_j implies full span: use an invertible base minor for the original image, augment its columns by a preimage basis for the residual cokernel, and the coefficient at degree dim(⊕ C_j) after block elimination is nonzero.

In case 2 take a single cyclic neighbor donor per receiver. Its projected factors in each axis are K-independent; the crosses and diagonals span a K×K rectangle, and the K projected diagonals are independent inside it. The other projected diagonals are freely generic modulo this rectangle. Consequently the image of the crosses has dimension min(J,F), giving surjectivity by F≤J. The graph is a permutation, so the maps in different receiver slices require disjoint donor domains.

## 2. Edge targets and independent outside evaluations

For case 3 we can assume F>0. Take q cyclic neighbor offsets 1,…,q in A vertices, and fix offset 1 as a matching. For one receiving j, the q donor spaces projected along Z_j are in direct sum by (q+1)K≤C. The projected Y_i spans Y/Y_j by K≥s. Write the ambient as M_j=(Y/Y_j)⊗(W⊕V), where W is the sum of these projected Z_i. In each rectangle for a neighbor i kill its own K projected diagonals and call the quotient H_ji. It is a direct sum indexed by u of spaces
```
H_ji,u = Y / (Y_j + C y_iu),    dim H_ji,u = s−1.
```
This identifies H_j=⊕_i H_ji with the W-summand modulo the selected diagonal lines. The remaining N₀=r−(q+1)K outside pairs include any extra arms. Project their components to (Y/Y_j)⊗V and let N_j be the nullspace on the N₀ labels. Define
```
e = q(s−1) − (K−1),      0≤e<s−1.
N₀ − s·dim V = qK(s−1)−F ≥ K e.
```
The outside projected matrix is full spark in the needed sense: every subset of s·dim V columns is independent, because rank-one products span and each outside pair is freely chosen before any further conditions. When dim V=0 the empty subset suffices. Therefore its rank is s·dim V and projection from N_j onto any Ke chosen label coordinates is onto (unselected labels span the whole image). This proves that H_j→C_j is onto and its kernel R_j is exactly the image of N_j under the outside W components, modulo the selected diagonal lines. Nothing requires the outside W components to be freely chosen in every receiver simultaneously.

## 3. Donor cokernels and isolate one matching

Choose d_ji,t=σ_ji d_it, with the d_it pairwise distinct for each i. For σ=1 the tall map D_i:U_i→⊕_(j adjacent) H_ji splits by u. For fixed u, after nonzero column rescalings it is the joint map from Y_i/C y_iu of dimension K−1 to q quotients H_ji,u of dimension s−1. These restrictions are generic: any desired generic kernel in Y_i containing y_iu extends to a codimension-(s−1) subspace of Y containing y_iu; choose a K-plane Y_j complementary to C y_iu within that extension. The dimension is K+1 for the extension, and the construction realizes the chosen kernel. Thus the joint map is injective and the map omitting its matched edge is onto because (q−1)(s−1)<K−1. These nonempty opens hold jointly for all i,u. The dual cokernel splits into e-dimensional spaces of linear relations, one per u. Each projects injectively to the matched edge by surjectivity on the other q−1 targets. Its forms on that matched edge are thus e independent functionals on H_ji,u (vacuous if e=0).

Let H=⊕ H_ji, let R=⊕ R_j, and let D=⊕ D_i with the edge scales. The transfer of §1 factors as U→H→H/R. Since the last map is onto, surjectivity is equivalent to R→H/im D being onto. For e=0 this is automatic. For e>0 choose σ=δ on the matching and 1 elsewhere. The donor's dual-cokernel coefficients on the scaled edge multiply by δ⁻¹. Multiply every such row by δ and let δ→0. This isolates the matched edge for each donor. In the limit it suffices to show, for each j and its matched i, that its matched forms on R_j give onto C^(Ke).

## 4. The matched quotient is generically onto

Fix the receiver and its incident factors, then use the outside labels of §2. The matched forms for each u are e independent functionals on Y/Y_j, annihilating the line of y_iu. They depend on Y_i and y_iu and the receiving subspaces for donor i, not on the choice of basis within an outside group. For each such group h, generic Y_h+Y_j=Y since 2K≥B, so the e forms remain independent on Y_h. For the extra arms the Y factor is freely chosen. Choose Ke distinct outside labels and partition them into K disjoint batches of e labels. The matched e×e evaluations on the corresponding Y factors are invertible for each batch generically: vary the ordered bases of any involved outside groups, keeping their subspaces fixed. Even with several distinct chosen basis vectors in one group, independence of each finite minor is generic, since the evaluation from that group onto C^e is surjective and its generic basis is an open condition. Finitely many such opens and the full-spark condition of §2 coexist because they are nonempty opens in the same irreducible factor space.

The outside Z factors have free W coordinates while their V projections remain fixed. For each u set the coordinate along the projected z_iu equal to 1 on batch u, 0 on every other outside label. Then the maps from N_j to C^(Ke) are exactly the selected Ke coordinate projections followed by the invertible batch matrices. They are onto. The forms factor through R_j by construction, proving the required statement. This single-receiver specialization proves a nonempty open in the actual common factors; take the intersection of those opens for all receivers, without trying to make all the displayed coordinate assignments at once. The matching limit has full row rank. Thus for a nonzero generic δ so does R→H/im D, and then a nonzero generic ε gives a full tangent map. This completes all cases.

## 5. Exact H3 application

In the official problem, 4≤a≤b<c<(a−1)(b−1) and r=ceil(abc/(a+b+c−2)). A permutation (A,B,C) of (a,b,c) satisfying the theorem with, e.g., K=floor(r/A), T=r−AK therefore gives the official conclusion: a nonzero abc-row minor of the full Jacobian has total degree at most 2abc in the factor variables. By iterating univariate interpolation on {0,…,2abc}, there is a nonzero specialization on that grid for all factors. The same fixed factors serve every output tensor.

For every integer m≥3 take A=B=m², C=2(m−1)(m²−1), K=m(m−1), T=0. This is strict H3 (C>B and 2(m−1)<m²−1), and (B−K)C=K(A+B−2), so the count is perfect with r=AK=(m−1)m³ and F=J. Here s=q=m, e=1, and (m+1)K≤C holds. No parity or size cutoff is used. The old independent-block obstruction for odd m is passed by coupling, not disproved for independent blocks.

No claim of generic full rank is made for formats that fail the displayed hypotheses in every order. In particular there is still a budget gap when r+floor(r/A)(B+C−2)<BC even on every axis; unequal numbers of marks per slice have not been justified by this equal-count argument. No general H3 proof, Lean, or official submission.
