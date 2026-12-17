# FIRST_1000 §§1–4: coefficient symmetry and the whole Hessian

This is a paper bridge for FIRST_1000 §2. It uses the genuine contact identity from MIXED_HESSIAN Step 1: on the generic contact incidence each \(Z\cap K_i\) annihilates the symmetric mixed products of the actual contact \(J_i\). The identity covering full support, and the separate movement and contact flag bounds of FIRST_1000 §1, are not proved anew here.

## Why generic coefficients are full spark even when they move

On the irreducible product of labelled rank-one factor inputs, restrict to the open of maximal rank of the literal tangent matrix and independent pair radials. Under the assumption of generic defect its conormal solutions form a positive-rank vector bundle (choose any invertible pivot minor to trivialize). Its projectivization is irreducible and dominates the input. Label permutations act on this bundle; distinctions such as rank chart or choice of a basis are not changes of component. Fix \(i\) and restrict to the generic rank strata defining the frozen \(J_i\), its two projection ranks, and the subspace of old radial sums belonging to its mixed product. Every such rank is invariant under permutations of all labels other than \(i\), and rational constructions can be covered by minor charts; rank strata here are dense opens of this incidence. This uses the actual generic contact construction, not an arbitrary chosen component of an incidence scheme.

Let \(D\subset\mathbf C^{R_0}\) be the \(l\)-dimensional space of coefficients of old sums in that mixed product. For a set \(I\) of \(e\) old labels, the rank of \(D\to\mathbf C^I\) is determined by minors. At the generic point all these ranks are equal by permutation symmetry. At least one has rank \(e\) if \(e\le l\), as a row basis for \(D\) has rank \(l\); therefore all do. The relative Grassmannian of \(e\)-planes in \(D\) has an open where restriction to each such \(I\) is invertible: the open for one \(I\) is nonempty by choosing preimages of its coordinate basis, and the intersection is nonempty by irreducibility. This proves full spark of a generic \(e\)-plane. It does not claim that the coefficient plane is independent of the old marks; its dependence is allowed in the uniform old-pair differential lemma (SIXTYFIVE §1, independently proved in the large-handoff receipt).

## Whole-plane products and the fiber count

After quotienting by the own marks, write \(U_1,U_2\) for the pure projection kernels of \(J_i\) on their nonzero axes. Split \(J_i\) into these two pure spaces and a complement of dimension \(\ell=n_1+n_2-m\); the complement injects into each axis modulo the pure space, by the definition of the corresponding kernel. Thus in bases of the projected axes the symmetric products have the direct block description: the pure–pure rectangle, the two pure–mixed rectangles, and the symmetric square in the mixed–mixed block. In characteristic zero their dimension is
\[
 T=n_1n_2-\ell(\ell-1)/2.
\]
Writing \(\mathcal M\) for the product image, \(d=(a-1)(b-1)-R_0\) for the own-pair conormal dimension, and \(l\) for the intersection with the span of old projected radial products, the mixed annihilator in \(K_i\) has exact dimension \(d-T+l\). The frozen Hessian identity gives \(d-T+l\ge g\) and hence \(l\ge T-H+m+j\), since \(g=d-H+m+j\). The old projected pairs are generic (projection modulo the fixed own pair is dominant in both axes).

Consider the incidence with recorded \(m\)-plane and recorded \(e\)-coefficient plane. Near a true full-spark witness use a constant-rank space of mixed products of dimension \(T\). Impose that the \(e\) old sums vanish modulo \(\mathcal M\). Keeping the actual plane fixed, the differential in the old pairs and their coefficient columns surjects onto the ambient quotient in each of the \(e\) components, using uniform auxiliary submersion. Restricting coefficient variations to a normalized matrix chart of the Grassmannian does not change this image: for a chart with invertible \(e\)-column pivot, subtract the unique infinitesimal left multiplication making the pivot derivative zero. That removed infinitesimal combination of the \(e\) sums is zero in the quotient at the witness. Hence the incidence dimension is at most the old pair dimension plus
\[
 m(L-m)+e(R_0-e)-e((a-1)(b-1)-T).
\]
This upper count also works on a singular plane stratum, by performing the smooth surjective count in the variables with the plane fixed. Over generic old pairs the actual incidence gives at least one \(m\)-plane with the required \(l\), and the coefficient fiber contains the full-spark open in \(\operatorname{Gr}(e,l)\) of dimension \(e(l-e)\). The same local rank argument holds along this open; one can shrink to a dense stratum of the dominating incidence where \(l\) is constant. Comparing dimensions yields
\[
 e g\le e(d-T+l)\le m(L-m).
\]
This is the precise whole-plane implication, not a replacement by arbitrary contact planes.

## Relation to the quantitative cases

For §3 the old-count gates are applied to \(R_0=r-1\) and \(R_0=r-t\), with \(t\le a\), and never to the rank of the moving coefficient plane alone. The hypotheses stated there of DUAL_SUBMERSION imply a uniform result on the old mark open; the more general SIXTYFIVE lemma handles it as well. For the second exit use the selected-count variation with \(t=\lceil(H+e_0)/m\rceil\), so \(H+e_0\le tm\), and \(m\le b-t\). The annihilator after the moving-radial correction contradicts that uniform result. For §4 the general-position tests are those of realizable GRAPH_QUOTIENTS and paired blocks, not of the unknown contact plane. Its constants in (9)–(12), the paired-block inequality from EFFECTIVE_FIRST_10000 §2.2, and FIRST_1000 §§5–7 are inherited rather than independently certified here.
