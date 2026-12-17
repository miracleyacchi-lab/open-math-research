# Large-first-axis paper handoff: FORTYEIGHT → SIXTYFIVE → FIRST_1000

This receipt audits the large-axis dispatch and independently proves the two geometry bridges described in §§2–3 below. It is separate from Lean or official acceptance. A box passing a rational inequality is not evidence that its *inherited* geometric implication is correct.

## 1. Disjoint top-level dispatch

Use strict admissibility, \(L=a+b-2\), \(r=\lceil abc/(c+L)\rceil\), \(E=ab-r\). The [frozen integrated theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md#L31), through TWENTYFIVE, hands \(a\ge48\) to FORTYEIGHT (58927f725…). In FORTYEIGHT, \(a\ge65\) is delegated to SIXTYFIVE (1660eff1…), not tested with the 48–64 cover. SIXTYFIVE delegates \(a\ge100\) to HUNDRED (43bae360…), which delegates \(a\ge142\) to BALANCED_HESSIAN (141001c1…), which delegates \(a\ge1000\) to FIRST_1000 (e4a9da05…). Therefore the active branches, before short/gap reductions, are:

| First axis | Width tested by the named inner paper | Complementary width |
|---|---|---|
| \(48\le a\le64\) | \(b<400a\), FORTYEIGHT | \(b\ge400a\) |
| \(65\le a\le99\) | \(b<400a\), SIXTYFIVE | \(b\ge400a\) |
| \(100\le a\le141\) | \(b<100a\), HUNDRED | \(b\ge100a\) |
| \(142\le a\le999\) | \(b<100a\), BALANCED_HESSIAN | \(b\ge100a\) |
| \(a\ge1000\) | FIRST_1000 all widths | none |

Complementary widths follow from *the later integration* SEVEN_EIGHT_PROOF (b505b832…), not from its seven/eight-row theorem. LINEAR_NEAR gives \(1\le c-L\le b/3\) and LINEAR_MIXED gives \(c-L\ge b/3\), at the matching size and width thresholds. The integer ranges cover both sides of \(b/3\) including equality. The global short/diagonal theorem disposes of \(c\le L\); the width-free THIRD, and the relevant exact gap theorems, are separate dependencies.

The ratio covers consume \(c>L, E>3b, sL<E<(s+1)(L-s)\), with \(Q=E/L\), \(s=\lfloor Q\rfloor\) and \(2s+1\le a\). The boundary \(E\le3b\), canonical equality and canonical positive layers are outside these local covers and are used *as previously proved*, not extrapolated. Numerical root ranges bound the actual \(Q\) by \(s<Q<s+1-s(s+1)/L\) and \(Q>3/(1+(1-2/a)/(b/a))\). In SIXTYFIVE the residual rational \(Q\)-split at \(8/5\) leaves no possible point at the joining equality: both boxes include it, except when the strict natural endpoint makes it impossible. Its short-bin exit is a valid preceding route since \(L\le L_{\max}\) and \(Q\ge s+1/2-W/L_{\max}\) imply \(L-2(E-sL)\le2W\); equality is covered by the packet lemma.

Frozen scripts were run independently and their two-line outputs agree byte-for-byte with archived outputs. SIXTYFIVE gives 695 leaves (98 empty, 230 width, 10 short-bin, 177 submersion, 179 mixed, one low split); HUNDRED gives 792 (151 empty, 119 width, 56 short-bin, 330 submersion, 135 mixed, one low split); BALANCED_HESSIAN gives 646 (39 empty, 169 width, 403 submersion, 35 mixed). A leaf is a parameter box, not a finite sample of individual tensors.

## 2. Uniform old-pair submersion, including correlated coefficients

**Lemma (SIXTYFIVE §1, proved here).** Let \(d_1\le d_2\) and \(0<R_0<d_1d_2\). Define \(k_0\in(0,d_1)\) by \(k_0(d_1+d_2-k_0)=R_0\). At generic \(R_0\) marked projective pairs, the differential of the actual map \((x_j,y_j,u_j)\mapsto\sum_j u_j\otimes x_j\otimes y_j\) is onto for **every** full-spark coefficient tuple \(u_j\in\mathbf C^e\), \(1\le e\le k_0\). The coefficients may be correlated with the marks.

Every nonzero form vanishing at all \(R_0\) generic pair products has rank \(>k_0\): the projective rank-\(h\) stratum has dimension \(h(d_1+d_2-h)-1\), and each marked pair on its zero locus costs one dimension. Its incidence has dimension smaller than that of the pair space when this dimension is less than \(R_0\). A differential annihilator would be a nonzero linear \(F\) from the coefficient space to such forms, with \(F(u_j)\) separately singular at its own mark. Sort indices by rank of \(F(u_j)\); let \(k\) be the last rank among the first \(e\) indices. Full spark makes these a basis, so \(k>k_0\), and \(k\le d_1-1\) by separate singularity at that pivot; \(e\le R_0\) follows from \(R_0=k_0(d_1+d_2-k_0)\).

In this pivot basis the \(e\) image matrices determine \(F\); no parameters for the change to that basis are needed since it is the only question of existence of some \(F\) and some coefficient tuple. Each pivot image matrix of rank \(h\le k\), together with its paired mark, contributes at most \(h(d_1+d_2-h-2)\) parameters **over** the unrestricted mark dimension, since the two kernel conditions have codimension \(2h\). This is at most \(k(d_1+d_2-k-2)\), since the function increases on the integers from 0 to \(d_1-1\). Each remaining coefficient has \(e-1\) projective parameters and its assigned mark costs at least \(2k\), omitting further incidence equations only to upper-bound dimension. For each finite rank/order stratum, dominance requires
\[
 R_0(2k-e+1)\le e\big[k(d_1+d_2-k)-e+1\big].
\]
The difference of its left and right sides at \(k_0\) equals \(R_0(2k_0-2e+1)+e(e-1)>0\); the derivative for \(k\ge k_0\) is \(2R_0-e(d_1+d_2-2k)\ge k_0(d_1+d_2)>0\). This proves uniform non-dominance without assuming independent coefficients.

For the reduced sizes \(d_1=a-1,d_2=b-1,R_0=r-1\), the residual \(E>3b\) implies \(R_0<(a-1)(b-1)\); for old unreduced marks \(R_0=r-t_0\) one has \(R_0<ab\). A box bound \(t(1+(1-t)/x)<r_*\le R_0/(ab)\), \(0<t<1\), \(x\le b/a\), gives \(ta(a+b-ta)<R_0\). In the reduced case this forces \(ta<a-1\): at \(a-1\) the left polynomial is \((a-1)(b+1)>(a-1)(b-1)\) and it is nondecreasing up to \(a\). Then the reduced rank polynomial at \(ta\) is smaller still. In both cases \(ta<k_0\), justifying a common submersion bound for integer \(e\le ta\).

## 3. Actual radial graph blocks and the compressed-plane handoff

Write \(A=a-1,B=b-1,V=(\mathbf C^a\otimes\mathbf C^b)/\langle x_i\otimes y_i\rangle\), with \(\dim V=E\). Let \(S\) be the sum of the actual projected contact planes, of dimension \(H\); \(M=\dim(S\cap U_i)\) for the image \(U_i\) of the pure second arm, uniform on the symmetric generic stratum. For a balanced block of size \(u\) with \(B<u\le2B\) reserve \(k\ge2\) first rows. This derives the genuine realization in BALANCED_HESSIAN §3 before using its Grassmann bound.

Write a block as \(W\oplus U\oplus U'\) of sizes \(2B-u,u-B,u-B\). Choose a second mark \(y_0\), and identify a complementary space \(Y\) of dimension \(B\) with \(W\oplus U\). The first two rows map \(Y\) isomorphically to \(W\oplus U,W\oplus U'\), agree on \(W\), and send \(y_0\) to zero. Each further row \(j\) maps \(Y\) to \(U'\) via a freely chosen graph matrix \(T_j:W\oplus U\to U'\) and also kills \(y_0\). The joint quotient kernel is spanned by **actual rank-one radials**:
1. \(e_1\otimes y_0,e_2\otimes y_0,(e_1+e_j)\otimes y_0\) for \(j\ge3\);
2. \((e_1-e_2)\otimes w\) for a basis of \(W\);
3. \((e_j-\lambda e_2)\otimes v\) for an eigenbasis \((v,\lambda)\) of the \(j\)-th row map identified with an endomorphism of \(Y\) via the second row's isomorphism.

The last endomorphism maps into the \(U'\)-summand and is diagonalizable generically: its restriction to that summand has distinct nonzero eigenvalues, and the complementary zero eigenspace has the full remaining dimension. Independence of the displayed radials follows by first projecting to each private \(e_j\otimes Y\) and then to the \(W\) and \(y_0\) components. Their count is \(k+(2B-u)+(k-2)B=kb-u\), exactly the kernel dimension. At the retained marks, the row arms are the first two coordinate \(B\)-planes and the prescribed graphs. Any generic first pair of \(B\)-planes is conjugate to the coordinate pair, and each of the remaining graphs is independently generic in its chart. Use disjoint first rows for all blocks; kill unused first rows by coordinate rank-one products. The resulting quotient has exactly \(r=ab-E\) independent radials.

The existence of an \(H\)-plane meeting each tested \(B\)-plane in dimension \(\ge M\) is closed on the open of independent radials and full test-arm dimensions: use the relative Grassmannian, rank-minor equations, and its proper projection. Thus absence at the displayed specialization would contradict its occurrence for generic actual data. The argument needs no genericity of the moving contact space. If \(h_i\) enlarge the intersections with individual blocks so \(\sum h_i=H\), then generic independent block tests imply
\[
 k M(u_i-B-h_i+M)\le h_i(u_i-h_i).
\]
Indeed for a fixed \(h_i\)-plane, choose an \(M\)-plane therein and then a \(B\)-plane containing it, giving the usual codimension at least \(M(u_i-B-h_i+M)\) when positive; add \(h_i(u_i-h_i)\) for the choice of the \(h_i\)-plane. Dividing by \(u_i^2\) and averaging with weights \(u_i/E\) proves the scalar condition (B) of BALANCED_HESSIAN: put \(x=M/B,v=H/E\), and choose \(\beta\le kB/u_i,\tau\le u_i/B\). When the bracket \(1-(1-x)/\tau-h_i/u_i\) is negative its weakened inequality is automatic; otherwise multiplication by the lower factor bound is valid. The quadratic right side is concave. This explains why FORTYEIGHT can improve \(\beta\) by replacing the worst block upper size 2 by the true rounded upper size without changing geometry.

For the compressed test one still needs the genuine **Hessian annihilation input** MIXED_HESSIAN Step 1 and the old-label symmetry of the original contact incidence. Given those, the remaining count is exact. Let \(J_i\) have dimension \(m\); select a general recorded \(h_1\)-plane \(J'\) within it. Its symmetric mixed products span \(T'=n'_1n'_2-\binom{n'_1+n'_2-h_1}{2}\), by splitting the two pure kernels and a complement injecting into both axes (the complementary square contributes its symmetric part). Let \(\mathcal M\) denote this product space and \(l\) the dimension of its intersection with the span of the \(R_0=r-1\) old projected products. Since the genuine space \(Z\cap K_i\) of dimension \(g\) annihilates \(\mathcal M\), \(d'-T'+l\ge g\) for \(d'=(a-1)(b-1)-R_0\).

If \(e\le l\), pass to a generic \(e\)-plane of the old coefficient kernel, with full spark by old-label symmetry before any specialization. On a constant-rank chart imposing that the \(e\) actual old sums vanish in the quotient by \(\mathcal M\) costs exactly \(e((a-1)(b-1)-T')\) local equations by §2. Coordinate row-basis changes give zero after projecting at a solution, so using a Grassmann coefficient chart loses no differential image. The recorded plane costs at most \(h_1(L-h_1)\), and its fiber over generic old pairs has at least \(h_1(m-h_1)\) parameters by varying \(J'\) inside the same actual \(J_i\), with an additional \(e(l-e)\) coefficient parameters. The local count yields \(eg\le e(d'-T'+l)\le h_1(L-m)\). This confirms the handoff from the old-pair submersion bound to the compressed numerical gate without treating either the unknown contact or the coefficient cuts as independent random objects.

## 4. Dependency audit and boundary of this receipt

| Inner exit used by the dispatch | Actual geometry consumed, not replaced by a box computation | Status in this receipt |
|---|---|---|
| SIXTYFIVE §2 and HUNDRED §1, short bins | NEGATIVE_BEYOND §§2–5 packet divided columns, clean matching, normalized shared bridge and exterior tests; NEGATIVE_TRANSFER §4 rectangle independence | Scoped trace; reference invariant/construction, not independently reproved here |
| SIXTYFIVE §3, main/raised width cap; BALANCED_HESSIAN §1 | MULTICAST §§1–5 and SMALL_Y populations, actual shared-slot lifts, FREE_M/WIDE_FREE joint exceptional ranks on varying support and exterior relations | Scoped trace; inherited joint incidence not signed off here |
| SIXTYFIVE/HUNDRED/BALANCED_HESSIAN projection and compression | Genuine pair quotient, ranked test arms; common-rank subspaces; EXACT_CONTACT_FLAG and FRACTIONAL_PURE_ARM; MIXED_HESSIAN Step 1; uniform auxiliary differential | Genuine balanced test arms, and submersion→compressed contact count shown in §§2–3; foundational contact identities are used, not reproved |
| SIXTYFIVE §4 nodal tightening | LINEAR_MIXED §2.2, TORUS_HIGH §1: sample loss on actual normal/contact flag; not new geometry at a new ratio | Scoped trace; independent proof not signed off |
| Submersion exit | FIRST_1000 §1 selected-count variation, then MOVING_RADIAL on genuine full-spark outside scalar relations; §2 uniform submersion excludes its annihilator | Uniform final implication shown in §2; moving correction inherited |
| Mixed exit | TORUS §1.1 genuine moving quotient, then TORUS §2 closed degeneration and MIXED_GROWTH §§1–3 one-code minimization and uniform evaluation under correlated cuts | Inherited geometric and incidence inputs; no new numerical terminal assumption; FORTYEIGHT §§2–3 are distinct refinements |
| Outer widths | SEVEN_EIGHT integration LINEAR_NEAR and LINEAR_MIXED, separately short / diagonal | Threshold and both endpoint handoffs checked; theorem internals inherited |
| \(a\ge1000\) | FIRST_1000 §§1–7, and its fixed inputs from EFFECTIVE_FIRST_10000, exact contact flag and genuine shifted-arm incidence | Arithmetic dispatch checked; homogeneous arbitrary-\(a\) argument not independently rederived in this receipt |

No missing top-level case and no new gap were found in the independently closed submersion and balanced-graph bridges. This is **not** an independent closure of the entire \(a\ge65\) paper: separate nested incidences, including the width/exterior and FIRST_1000 long-ratio branches, remain inherited. Do not promote them to reverified by this receipt. In particular no part of this memo equates a numerical certificate with rank or with a proof assistant acceptance.
