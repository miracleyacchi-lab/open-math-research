# Master row 1: short third axis, diagonal, and the four initial gaps

**Theorem (integration of the frozen inputs below).** Let
\(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\).
If \(c\le L+4\), the differential of rank-one addition at a suitable list of \(R\) marks is onto over \(\mathbb C\). The marks can be chosen with all coordinates in \(\{0,\ldots,2abc\}\) **before** the target tensor is specified. The strict upper endpoint is retained throughout. No rank bound for general \(c>L+4\) is used.

The source is the frozen [complete integration](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md) §§1–2, with the theorem interfaces below. File paths in the tables are relative to Friedland/Workstreams/RECT-H3, at the stated commit; companion replay files are in the same directory. The prior [row-1 geometric audit](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ActualSeams/Early/AUDIT.md) explicitly lifts normalized first-order finite-field matrices. This note uses—not re-proves—every full theorem invoked below.

## 1. Exact dispatch

Set \(d=c-L\). The six conditions \(d<0\), \(d=0\), \(d=1,2,3,4\) are disjoint and exhaustive in this row. Always check strict admissibility *before* assigning a row.

| \(d\) | Frozen theorem actually invoked | Scope and mathematical output |
|---|---|---|
| \(<0\) | 1143b1e84bb5064a036af022f064d35b68c583e2, 2026-12-16/complete-short-axis-and-unbounded-ratio-three/PROOF.md, “Short third axis: complete” | All \(4\le a\le b<c<L\), exactly \(R\) full tangents. The large-ratio theorem in the same file is not used. |
| \(0\) | 406860f29b06ae98dba887dbedf753496ea0803d, 2026-12-15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md | Exactly \(R=\lceil ab/2\rceil\) marks, including odd \(a,b\). |
| \(1\) | 86a6ee8426471beec4089b22aa4eda229bd8e4aa, 2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md §§1–5 | Full pivot and actual ordinary overflow, analytic and exact bounded exits. The separately named width-free THIRD is not used. |
| \(2\) | 6ca201c9358e479bda99f089e3dc1501e9db60e8, 2026-12-16/second-gap-and-donor-packing-limits/SECOND_GAP.md §§1–4 | Pure ladders, parity transport, and exact finite complement at \(c=L+2\). Not the different \(E\le2b\) theorem. |
| \(3\) | 141001c10a68f0a6627a01fb447b7a6a893048dd, 2026-12-16/balanced-hessian-and-third-gap/THIRD_GAP.md §§1–4 | Actual packet extension and multi-class transport; 607 verified packet allocations and 8 joint residual matrices in the finite complement. Not the width-free \(E\le3b\) theorem. |
| \(4\) | 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9, 2026-12-16/eleven-hundred-and-fourth-gap/FOURTH_GAP.md §§1–3 | Three-class exact rounding, sparse-class repair by a different owner word, and exact finite complement. Uses THIRD_GAP §§1–2 as lemmas, not the full-span conclusion at \(c=L+3\). |

The small-first-axis exits inside these four gap theorems use *older pinned individual results*, even if the master proof puts \(a\le12\) after its early row. In particular FIRST_GAP points to the a=4–6 closure rooted at 770ee67351d44ac9d36489d8f7579c205863e9e1 (and small-axis gap replay); the later three use the older a=4–8 archives. They do not invoke this master row or a theorem whose hypotheses include membership in the later master row. Reading the newer assembly in reverse is not a license to create a circular dependency.

## 2. Short-axis subdispatch and why width propagation is exact

The 1143b1e integrator applies the following first-axis bands:

| \(a\) | Frozen input |
|---|---|
| 4–10 | 7b3cb38197821eb350e5b4a026cf849e086df344, 2026-12-15/short-third-two-width-repair-and-seed-atlas/ATLAS_4_TO_10.md (G59). |
| 11–13 | 1c6ab03b347ad8dcd8556169a70df77d871b1388, 2026-12-15/short-axis-breakpoints-and-first-layer-lanes/ATLAS_11_12.md and ATLAS_13.md (G60). |
| 14–62 | 1143b1e84bb5064a036af022f064d35b68c583e2, SHORT_PACKET_31_62.md, SMALL_Y_BASES.md and TWO_EXCESS_BASES.md. The last two cover exactly 13+2 unselected starts, not endpoints guessed from samples. |
| 63–580 | Same 1143b1e pin, SHORT_63_PLUS.md, which also covers an overlap through \(a=1017\). |
| \(\ge581\) | ae6d81d131ddc15f96c2f788901e16af08bb476f, 2026-12-15/linear-width-and-upper-color-second-layer/SHORT_LINEAR.md and its exact bridge files SEED_BRIDGE.md, SEED_581.md. |

For fixed \(a,\kappa=c-b\in\{1,\ldots,a-3\}\) and parity of \(b\), put
\[
 D_s=a-2-\kappa,\quad J=a+\kappa-2,\quad S=ab-2R.
\]
We have \(L+c=2b+J\). Thus \(S\) is the greatest integer with parity \(ab\) not exceeding \(abD_s/(2b+J)\). This bound is strictly increasing in \(b\) and has limit \(aD_s/2\), never reached. For a candidate positive \(S<aD_s/2\), its first possible width is the least integer of the given parity at least \(SJ/(aD_s-2S)\) and at least the first admissible width; values with empty plateaux simply produce no new actual start. The same rule with immediate passage applies for \(S\le0\). Since a positive denominator in this expression is an integer, all starts occur by the maximum of the first admissible width and \(aD_sJ/2+2\). This bound does not assert that all listed integers occur: the scan retains exactly the changes of \(S\).

On a plateau, passing from \(b\) to \(b+2\) also passes from \(c\) to \(c+2\) and \(R\) to \(R+a\). The fixed literal G59 width-lift theorem, not constancy of rank of a tested matrix, gives span at the new width from the relevant plateau start. No lift crosses a jump of \(S\) and no later-width seed is used backwards across an unproved plateau start. This is **not** the master lemma projecting the third factor at fixed \(R\).

The first-order G59 bridge is worth making explicit. Over \(\mathbb F_{1009}\), the original tangent matrix has an exact radial contribution. With perturbation \(z_i=e_{g(i)}+\varepsilon\zeta_i\), its quotient transposed is \(A_0+\varepsilon A_1\). Let \(B\) and \(K\) be full right-kernel and left-kernel bases at \(A_0\). The computed compressed map is \(KA_1B\). In bases with an invertible pivot block of \(A_0\), the residual Schur block is \(\varepsilon KA_1B+O(\varepsilon^2)\). A full-column-rank compressed map gives a nonzero leading coefficient in a suitable maximal minor; reinstating the exact radial contribution proves a nonzero maximal minor of the original uncompressed tangent map over \(\mathbb F_{1009}(\varepsilon)\). Lift the polynomial coefficients of the **literal** tangent minors to integers, not arbitrary row-reduced nullspaces. Neither a successful numerical rank tolerance nor a specialization of \(\varepsilon\) in the finite field is assumed. The audit independently replayed 10 of 39 first-order starts and checked the full 39-key catalogue; remaining archived records are inputs, not claimed recomputed.

## 3. Boundary and exact positive-gap certificates

At \(c=L\), if one of the first factors has even dimension \(2K\), choose the other first factor as sliced axis \(A_s\) and the unsliced factors as \(B_s=2K,\ C_s=L\). Here \(A_s\ge4\), \(B_s,C_s\ge2K\), \(K\ge2\), and \(R=A_sK\). In sliced-matching case 2 the exact budget is
\[
 R+K(B_s+C_s-2)=K(A_s+B_s+C_s-2)=2KL=B_sC_s.
\]
Thus it meets the hypotheses with zero extra arms. This also allows \(a=b\) even. For odd \(a,b\), BOUNDARY writes \(a=2u+1,\ b=2v+1,\ t=(ab-1)/2\). It proves span with \(t\) full tangents and just the third arm of one last mark, except two finite cases; enlarging that arm to its full tangent preserves span and gives \(R=t+1\). Its 2D block evaluated lines span their individual \(Z_j^\perp\); the 3D block contributes the injective image \(H\) of codimension \(g=v-1\). Outside the two exceptions the \(Z_j^\perp\) jointly span \(C^*\). Symmetry and submodularity of generic ranks of their images in \(C^*/H\) give each subset at least its cardinality, so independent representatives exist; multilinearity permits actual attainable evaluations. This argument uses the same original marks, not genericity in unrelated fibres. The cases \((5,5,8),(7,7,12)\) use pinned literal full tangent certificates over \(\mathbb F_{1009}\).

For the positive gaps, a certified integer packet allocation verifies hypotheses of the frozen **geometric** sufficient germ: actual leading full-pivot rows, two-arm differences, true overflow dependencies when charged, and slot-load receiver rank on a common open factor family. Thus an arithmetic count alone is not a proof. The finite *joint* quotient exits are separate:

| Gap | Frozen finite selector | Final reduced joint-rank inputs |
|---|---|---|
| 1 | first_gap.py, first_gap_packets.json | first_gap_residual.py: exactly \((12,14),(19,20),(20,20)\), with \(c=L+1\). |
| 2 | second_gap.py, second_gap_packets.json | second_gap_residual.py: \((a,b,c)=(11,17,28)\). |
| 3 | third_gap.py and packet replay | third_gap_residual.py: exactly \((9,9),(10,10),(11,16),(12,12),(12,14),(19,22),(20,20),(24,24)\), with \(c=L+3\). |
| 4 | fourth_gap.py and packet replay | fourth_gap_residual.py: exactly \((12,36),(15,19),(17,27),(19,23)\), with \(c=L+4\). |

These charts invert actual nonzero pivots, compute ordinary relations and kernels in maximal-rank charts, and verify full rank of a reduced joint matrix. Unit denominators mod 1009 prove that the same rational chart and its required determinant remain nonzero in characteristic zero. Reverse the actual row limits to obtain span in the genuine factor family. No rank-constancy claim about unverified lifts of arbitrary kernel bases is needed. The selectors and fixed logs are theorem inputs here; none are claimed re-run by this assembly. In particular neither 7,995 arithmetic third-gap transport entries nor their donor-mask alternatives are 7,995 ambient tensor-rank evaluations.

## 4. From genuine span to the official degree and quantifier order

In the standard basis the actual map on velocities at marks \(x_t,y_t,z_t\) is
\[
 (u,v,w)\longmapsto\sum_{t=1}^{R}
 (u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t).
\]
Its image is precisely the indicated sum of affine tangents (or contains the spanning collection if a construction used extra single arms). The frozen branches give a nonzero \(abc\)-square minor of this literal matrix as a polynomial in its marks; at any complex full-rank witness pick a nonzero minor. Entries have degree 2 with integer coefficients, so the total degree is at most \(2abc\), hence each separate variable has degree at most \(2abc\). A nonzero polynomial of that multidegree cannot vanish everywhere on the product of \(2abc+1\) distinct scalar values in each variable: write in one variable and apply the root bound to its coefficients inductively. Choose a nonvanishing grid point on \(\{0,\ldots,2abc\}\), equivalently coordinates in Fin \((2abc+1)\), once and for all. Surjectivity at that point then yields complex velocities for **every** target tensor. This proves the stated early-row result with the frozen inputs. There is no claim of a self-contained rederivation of those inputs, Lean verification, or official acceptance. No upper-equality proof is needed.
