# RECT-H3: exact conormal interpolation at every prescribed rational block ratio

**Mathematical status: partial paper proof of the exact target.** No unconditional claim for the entire domain. No H2 rederivation. Target `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. This manuscript proves an optimal local interpolation theorem for every integer 2 ≤ h < K, once its two other dimensions pass explicit finite thresholds. It also proves global H3 for every fixed rational slope r/c>1 (with the explicit block sizes/thresholds below), including perfect infinite families with an unbounded shape ratio c/a. The inequalities in the conclusion are hypotheses of the new theorem, not a repetition of the earlier Δ-region analysis.

All vector spaces are over C. A full tangent at (x,z,y) is
`X⊗z⊗y + x⊗Z⊗y + x⊗z⊗Y`; an extra output arm is `x⊗z⊗Y`. In a conormal calculation its annihilation means one actual bilinear vector evaluation, not h independently placed scalar evaluations.

## 1. Generic kernels on projected Segre supports

Let Γ be a bipartite graph on the actually incident rows and columns, with N edges, v vertices and cΓ connected components. Evaluate a decomposable scalar covector on its live cells. At any point with all factor coordinates nonzero the affine tangent of the projected products has dimension v−cΓ: after scaling each edge by the inverse of its nonzero value, the tangent is the image of (u,w)↦(u_i+w_j)_(ij∈Γ); its kernel consists of the opposite constants on each component. The projected products span the ambient coordinate space (use coordinate factors). If b<v−cΓ and N−b>0, the span of N−b generic products is a generic (N−b)-plane, in the sense that the span map is dominant. In fact the points can be chosen independent, and at each chosen point its tangent together with the other N−b−1 products spans the ambient space: fix that point and choose the other products successively in the quotient by its tangent, using the spanning property. This is a nonempty open for each label, so the opens intersect. In the differential of the span map, varying a chosen point gives arbitrary values on that basis vector modulo the span; hence the differential onto Hom(span, quotient) is surjective. This proves dominance in characteristic zero and allows arbitrary generic-kernel nonvanishing conditions.

## 2. Optimal marked rectangle

Let H have dimension h and fix K full-spark functionals λ_j on H (every at most h distinct functionals independent). On an m×n rectangle with n≥K>h≥2, mark the first K columns and g rows, 1≤g≤min(m,K), with distinct labels on rows, each matching a column label. Relabel locally so the g paired cells are diagonal. Let G be an H-valued array with zeros at the paired cells and with λ_i(G_ij)=0 along each marked row and λ_j(G_ij)=0 along each marked column away from the paired cells. Write
[
N=mn-g,quad ell=m+n-2,quad D_0=g(n-2)+Km .
]
The number of independent scalar restrictions on H-valued live cells is D_0 (two incident distinct labels are independent). **If D_0≥hℓ, the array is killed by N−ℓ actual evaluations.** If m=1, N=ℓ and the dimension count already gives zero. Otherwise the graph of live cells is connected: any two rows share a column because n≥3 and each omits at most one, and every column has a live entry. Its tangent dimension is m+n−1. Section 1 shows we can use a generic ℓ-plane W as scalar slice kernel after N−ℓ actual evaluations.

To show no nonzero G with all scalar slices in W, stratify by its H-value span P, dim P=p>0. Put q=h−p, and fix the subset Z of z labels zero on P. Full spark gives z≤q, so P has at most p(q−z) parameters. Each zero label causes loss of at most ℓ scalar conditions (a paired label has ℓ incident live cells, an unpaired column m≤ℓ). For p≥2, any class of nonzero restrictions proportional on P, together with Z, lies in a (q+1)-dimensional proper subspace of H*. Thus that class has size at most q−z+1. At a marked row with nonzero restriction, its own column is excluded and at most q−z remaining cells have two proportional restrictions. Consequently [G] has dimension at most Np−D_0+zℓ+g(q−z)+p(q−z)−1. The span of the scalar slices has dimension p. Requiring W to contain that span costs p(N−ℓ), or is impossible when p>ℓ. Relative dimension is therefore at most
[
-1-(q-z)(ell-g-p)<0.
]
If q=0 the product vanishes; otherwise ℓ−g≥n−2≥h−1≥p. Finite choices of p,Z and the class pattern do not affect this codimension conclusion.

For p=1, fix Z. The scalar slice now belongs to one fixed coordinate space, independent of the line P itself. Let v be the number of marked rows with labels outside Z and w=K−z≥2. The number of live cells forced to zero is exactly v(n−1)+w(m−v): a surviving column label's own paired cell, if any, lies in a row already counted. If v≥1 this count exceeds or equals ℓ, since the difference is (v−1)(n−2)+(w−1)(m−v). If v=0 all g marked labels lie in Z, so g≤h−1, and D_0≥hℓ implies (K−h)m≥(h−g)(n−2)≥n−2. Thus wm≥(K−h+1)m≥ℓ. In either case a generic W meets the fixed remaining coordinate space trivially. There are finitely many Z. This handles the scalar stratum without the invalid proportionality-class bound for p=1.

## 3. All h,K, exact local budget

Write D=K−h and choose
[
u=lceil(K-2)/D
ceil,quad n_0=2+uD,quad
g_*=lfloor uh/(u+1)
floor,quad t=lceil K/g_*
ceil,quad A_0=u(th-K).
]
Here g_*≥1, n_0≥K. Partition the K marks into t groups of sizes g_i≤g_* and allocate m_i=u(h−g_i) rows to group i, so m_i≥g_i and Σm_i=A_0. More generally the same proof permits positive rational u if n_0≥K and each m_i≥g_i is integral.

**Theorem.** In dimensions A×B×h with A≥A_0 and B≥n_0 (or with A,B exchanged), take K full tangents and T extra output arms. If
[
Tge AB-K-lfloor K(A+B-2)/h
floor ,
]
they generically span. The condition is also necessary, since each actual extra arm has dimension at most h and a full tangent dimension A+B+h−2. In particular it reaches the dimension bound with no integer loss, for every K>h≥2.

Proof: specialize the first and second factors of the K full points to corresponding distinct basis vectors and the third factors to the fixed full-spark λ_i. The conormal restrictions are exactly those of Section 2. Each of the t row groups against all n_0 columns satisfies D_0=hℓ, by (K−h)m_i=(h−g_i)(n_0−2). Evaluations supported in one such rectangle kill the entire A_0×n_0 core using A_0 n_0−K−Σℓ_i arms. Summing the equalities gives
[
sum_iell_i=A_0+t(n_0-2)=K(A_0+n_0-2)/h.
]
Outside the core kill each unmarked×unmarked entry individually. The remaining strips, transposing the one with new columns, are an S×K array F with S=A+B−A_0−n_0, and each column j in ker λ_j. A strip evaluation v^TFy is one genuine arm: take the marked coordinates of both factors equal to y and the new coordinates equal to the respective portions of v; all cross terms other than the intended strips lie in already killed cells.

For s≤h strip rows use k=floor(sK/h) rank-one scalar products u_i⊗w_i; assign w_i to h consecutive cyclic columns, using k successive runs, so every column meets at most s runs. Use full-spark u_i and generic nonzero support weights of w_i. Hall follows because j runs give jh incidences and a column counts at most s≤h, so the w_i are independent by a matching minor. Extend them to a basis. In its dual coordinates impose all s evaluation equations at the unused K−k columns and s−1 equations perpendicular to u_i on used columns. The remaining array equals Σ u_i⊗w_i⊗H_i. At each original column the active u_i are independent; hence its λ_j equation forces λ_j(H_i)=0 for every run incident there. Each run meets h distinct labels, so full spark implies every H_i=0. Cost sK−k. Split into blocks of h rows and a remainder; the floors add. Total cost outside the core is (AB−A_0n_0−SK)+(SK−floor(SK/h)). Adding the core cost gives the claimed threshold. The witness uses actual factors throughout; the resulting full-rank condition is open in all marks and extra arm factors.

## 4. Global H3 for a prescribed rational ratio; perfect unbounded families

For a target (a,b,c) let r=ceil(abc/(a+b+c−2)), L=a+b−2, E=ab−r. If h divides c, the two dimensions a,b meet Section 3's thresholds, and
[
E/L le K/h le r/c,
]
divide the third axis into c/h blocks of width h and assign K distinct full points to each block; pad with additional points up to r. In a given block use its assigned K points as full tangents and the r−K others as actual third arms. Section 3 applies since E≤floor(KL/h). All block-spanning conditions are nonempty Zariski opens of the same irreducible parameter space of block-supported factors: the first two factors of other points are free in checking that block. Thus the conditions hold together and the full tangent map is onto. One nonzero abc-minor has total degree at most 2abc; successive univariate interpolation gives an integer witness in {0,...,2abc} in every coordinate, chosen before the universally quantified T. This is the original H3 output, not only an expected dimension in an auxiliary space.

In particular, for any fixed nonintegral rational r/c=K/h>1 in lowest terms the divisibility h|c is automatic and E/L≤r/c by the ceiling; every H3 triple at that ratio with the explicit two-axis thresholds is covered. For an integer ratio ρ≥2 take (K,h)=(2ρ,2), requiring even c for this application.

For **each rational ρ>1**, perfect triples exist with one fixed a and arbitrarily large b. Write ρ=K/h reduced when nonintegral; for integral ρ again use (2ρ,2). In the nonintegral case choose a sufficiently large with a≡0 mod K and a≡1 mod h (CRT); take arbitrarily large b≡1 mod h, b≥a. In the integral case choose a a sufficiently large multiple of K and b even. In both cases h|L, K|ab, so
[
c=h(ab/K-L/h),qquad r=ab-(K/h)L=(K/h)c.
]
Take a,b above the two-axis thresholds and a≥3K/h; then c−b=((h/K)a−2)b−a+2>0. Also (a−1)(b−1)−c=(1−h/K)ab−1>0 for sufficiently large b. Hence the formats are in strict H3 and abc=r(L+c), exactly perfect; c/a grows without bound. This proves infinitely many cases for each ratio, not every possible varying ratio and dimension.

## 5. What's still missing

For arbitrary H3, the reduced denominator of r/c can grow too fast for the local size thresholds, and when r/c=integer with c odd the even-block application above is insufficient. More generally, when neither a common exact-ratio block nor a budget-compatible partition is available, the argument does not close the target. In perfect formats every block must itself have exactly the global ratio; if r,c are coprime then there is no nontrivial such partition. This is a limitation of the construction, not a defectivity or counterexample claim.

The prior workstreams are reused, not rederived: the compressed strip route and generic Segre section route motivate Sections 1–3; the normalized conormal calculation and simultaneous block opens were already used in the repository. The arbitrary-h,K balanced rectangle incidence, the elementary support-graph proof useful for generic kernels, and the resulting exact rectangular interpolation and prescribed-ratio H3 range are the contributions written here. See AUDIT.md and TARGETS.json for pinned provenance, comparison scope and checks.
