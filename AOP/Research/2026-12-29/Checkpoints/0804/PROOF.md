# Arbitrary positive offsets: genuine paired upper and lower ranks in a square first-two-factor family

Status: mathematical proof for independent audit, no Lean certification. Uses the actual old second-order perfect relay (CP0785), its c0+1 star relay, and the arbitrary-Δ multistar upper theorem. New contribution: independence at the TRUE LOWER rank using Δ−1 stars and an explicit count of all remaining constant-size directions. All point motions are in actual factors. No priority claim.

## Theorem and rank arithmetic

Let a≥3, d=a (one D factor, square first two sizes), \(\Delta\ge2\), \(m=\Delta-1\), \(p=a-1\), \(K=p(2a-3)\). Put \(c_0=p(b+2a-3)\) and \(c=c_0+\Delta\), \(r_0=a p b\), \(S=a(b+2a-3)+\Delta\). Assume
\[
 \Delta(\Delta+1)\mid b,\quad
 b\ge 2m(K+1),\quad b\ge2\Delta m(m+1),\quad
 a b>(\Delta-1)[a(2a-3)+\Delta].
\]
Then format (a,a,b,c) has expected dimensions at EVERY secant rank. Indeed \(N-r_0S=a b\Delta\), so the displayed strict inequality gives \(r_\mathrm{up}=r_0+\Delta\) and \(r_\mathrm{low}=r_0+\Delta-1\). The upper theorem with J=1 and b divisible by Δ+1 applies at the upper (b≥2(Δ+1) follows here; for Δ=2, b≥2(K+1)≥14). We prove independence at the lower r0+m. This is an unbounded family for arbitrary a and Δ. Δ=1 was already covered for single d=a at b≥4. There is no claim for arbitrary unequal first two sizes and multiple Hamming-star source fibers at the lower.

## 1. Actual point family and the old tangent span

Use the CP0785 a-cell ordinary construction with c enlarged by Δ, so \(C=U\oplus H\), \(U=\langle f_{i,r}\rangle\) of dim p b and H of dim K+Δ. Ordinary marks \(w^u_{i,r}=f_{i,r}+h^u_{i,r}\) with generic physical h marks. Choose a single star source cell u_0 (call it u), the old cyclic graph of outdegree/indegree a−2 and B permutation σ cyclic step1. In the source use the A pattern \(u_{i,r}=a_r+t_i a_*\) and assign the p−1 outgoing directions one mark r each (old D rates only that mark), leave one r0 stationary initially; then give it small η rates to the unique missing receiver. Other cells old D rates generic. The old corrected second-order relation columns at η=0 span precisely the old incoming H direction lists (with now K directions in enlarged H combined with old exterior). At every receiver e,row ℓ, let
\[
 \mathcal Q_{e,\ell}=H/U_{e,\ell}
\]
be the Δ-dimensional row quotient by its K old exterior+incoming H vectors. The old columns' limiting span, consisting of independent old central pivots plus old corrected second-order basis, has dimension exactly \(r_0 S\): its codimension is \(a b\Delta\). This is the tangent rank of the old r0 points in this width; all old relations corrected at second order are independent since the incoming H vectors are independent. At later η small the chosen old basis remains independent, though its image may vary. We compute new quotient increments first at η=0.

Add m physical stars in source u with common A-vector a*, B marks \(v_t(\tau)=\sum_\ell v_{\ell,t} B_\ell^u(\tau)\), C marks \(h_{*,t}\in H\), t=1,…,m. Initially their D factor is fixed \(E_u\); a further small parameter ω will move them into one selected nonstar receiver e* of the old graph. Their D factor will be \(E_u+\tau\omega \mu_t E_{e_*}\), with distinct constants μ_t. Add no other points. These are actual product points, and all star C marks and B coefficients are independent parameters.

For the ordinary-star transfer, partition B rows into clusters of size Δ=m+1, by residues modulo \(B=b/\Delta\). No two in a cluster are consecutive under σ in either orientation, because B≥2. Source t_i cluster as \(z_H+\zeta a_i\), distinct local nodes a_i and centers, ζ small nonzero. Choose distinct ordinary mark rates λ_i within each cluster (in its assigned direction). Require the m×m deleted-row submatrices of the star B coefficient columns \(v_{\ell,t}\) on each cluster to be invertible (Vandermonde witness). As in the upper proof this is a nonempty polynomial open. All groups use the same ordinary mark index r throughout their source-star relation.

We will show that after the limiting old tangent span, the following new actual columns/combinations are independent:
\[
 \begin{array}{ll}
 \text{source star }A/B\text{ directions:}& m b,\\
 \text{source star }C\text{ directions:}& m(K+1),\\
 \text{ordinary-star first derivatives into other cells:}& m p b,\\
 \text{star exterior D radials:}& m p,\\
 \text{star-target ordinary-relation first derivatives:}& m p,\\
 \text{star-star first derivatives:}& m(m-1).
 \end{array}
\]
Their sum is \(m a b+m(K+2p+m)=m[a b+a(2a-3)+\Delta]=mS\) (since \(K=p(2a-3)\), m=Δ−1). This is the exact difference of tangent columns between ranks r0 and r0+m, so independence suffices.

## 2. Source block: mb plus m(K+1) independent new columns

Choose star H marks h_{*,t} independent, and for every row in source u require their projected m vectors independent modulo the old K-list \(U_{u,j}\). Each such rank condition is an individually nonempty polynomial open in the actual h variables and star marks: choose the K differences as independent physical H vectors, and choose the m star vectors to extend them to an independent list of K+m=dimH−1. Thus all simultaneous conditions hold generically by product. The central actual star B-replacement at row e_j from star t contributes \(E_u\otimes a_*\otimes e_j\otimes h_{*,t}\), whose W-row normal coefficient is nonzero at every j (our source A-star avoids every hyperplane). Modulo the old span these mb columns are independent in the source cell. The remaining source quotient in each row is one-dimensional, described by a nonzero form \(L'_{u,j}\in H^*\) annihilating \(U_{u,j}\) and all \(h_{*,t}\).

Additional star C replacements with directions from H have, in source residual row j, coefficient \(v_{j,t}\pi_j^u(a_*) L'_{u,j}(z)\) for H direction z at star t. They factor through the common quotient H/⟨h_{*,1},…,h_{*,m}⟩ of dimension K+1. We prove that the map from m such H quotients (one per star) has full column rank m(K+1) across the b source rows.

Because b is even (divisible by Δ(Δ+1)) and \(b\ge2m(K+1)\), select m(K+1) target rows j with pairwise disjoint sets \(\{j,\sigma^{-1}(j)\}\), e.g. choose alternating cyclic rows. For each selected source j, its old defining K-vector list \(U_{u,j}\) uses only rows j and σ^{-1}(j). We may prescribe any desired nonzero covector \(L'_j\) annihilating the same m independent star H vectors: choose K independent H vectors spanning a complement of their span in \(\ker L'_j\), and assign that row's old physical differences to this basis (set the receiver baseline h marks zero in its two used rows). As selected row pairs are disjoint, these assignments for all selected positions coexist at this specialization. Fix a basis of covectors annihilating the star span (size K+1), and assign one distinct pair (star index t, basis covector index h) to each selected row. At that row prescribe its \(L'_j\) to be that basis covector and \(v_{j,\cdot}\) the t-th coordinate vector. The evaluation map from m H quotients then has a nonzero square minor. Thus this is a nonempty polynomial open (use covector minors or any nonzero scaling thereof). This one rank witness may use B coefficients not satisfying the deleted-row Vandermonde conditions; the latter are a separate nonempty polynomial open, and the two meet because both are nonzero minors on the same independent parameter space. Consequently we can impose this full source C-column rank simultaneously with ordinary derivative transfer. It contributes exactly m(K+1) further independent quotient columns.

No count of any redundant source C-columns outside the indicated H directions is needed.

## 3. Other cells: ordinary-star first derivatives leave exactly one extra direction per row

At η=ω=0 use the actual ordinary-star relations from the arbitrary-Δ upper proof, now m stars and clusters of size m+1=Δ. For the assigned receiver e and its mark r, each source ordinary point i has m relations labeled by the stars, each using the same r across the source rows. After rescaling their derivatives by ζ, at the cluster coefficient limit the deleted-row star Vandermonde matrix separates the m directions into one for every other row ℓ in its cluster, with nonzero Cauchy coefficients. (The labels μ_t for star D movement are at present zeroed by ω=0.) In the missing receiver's r0 family, also divide by η before coefficient limit: at η=0 the family is exactly stationary and its first-order image is zero, and its η-leading formula is the same assigned-rate matrix. As in c0plusΔ, the q-vectors and directions are actual; all H differences are those from the SAME physical ordinary marks.

In receiver e,row ℓ, require the m images
\[
 [h^u_{i,r}-h^e_{i,r}]\quad
 (i\ne\ell,\ i\text{ in its cluster})
\]
to be independent in \(\mathcal Q_{e,\ell}\). Their source rows are all distinct from ℓ and σ^{-1}(ℓ), so the m vectors can extend the independent K old H list by arbitrary independent choices of physical H marks. This gives nonempty simultaneous polynomial opens. Thus all m ordinary-star relation columns per source point produce, through the deleted-row Vandermonde isomorphisms, exactly an m-dimensional subspace of each of the b row quotients. Across the p assigned nonstar receivers this gives \(m p b\) independent directions. They leave one-dimensional residual quotient per receiver-row, described by a form \(L'_{e,\ell}\) annihilating the K old basis vectors and these m transferred differences. These conditions and coordinates describe the limit ζ=0 on the projected maps, not a claim that the colliding original A slopes are allowed; actual small ζ will be chosen at the end.

Here we have not yet imposed the central star exterior radials in the nonstar receivers; instead we will count their independence in these remaining 1D row quotients. They might overlap the earlier directions in parts, but the following rank proof in the further quotient handles exactly that.

## 4. Remaining constant-size exterior/target/star-star directions

Let \(H_t(\ell)= L'_{e,\ell}(h_{*,t})\) for a receiver e. After dividing the nonzero receiver normal of a*, actual exterior star radial t contributes the row function
\[
 v_{\ell,t} H_t(\ell),\quad t=1,\dots,m. \tag{R}
\]
For each star t and assigned ordinary mark index r, there is an actual star-target kernel relation at its C vector h_{*,t}. Indeed
\[
 \sum_i v_{i,t}q_{i,r}(\tau)
 =a_r\otimes v_t(\tau)+a_*\otimes \sum_i v_{i,t} t_i B_i^u(\tau)
\]
is in the actual A/B tangent at star t (one A replacement and one B replacement, a genuine linear combination). Use this direction at star t then subtract the ordinary C replacements by the SAME h_{*,t} at points (i,r) with coefficients v_{i,t}. At τ=0 a true kernel relation. For initially stationary stars, its first-order source into the receiver assigned to r is \(-\sum_i \lambda_i v_{i,t}E_e\otimes u_{i,r}\otimes e_i\otimes h_{*,t}\) (the missing r0 family has common factor η). After quotient by the old and ordinary-star directions and dividing by \(\pi_\ell^e(a_*)\), its row functions, up to a sign, are
\[
 \mu_\ell v_{\ell,t} H_t(\ell),\qquad
 \mu_\ell=\lambda_\ell\pi_\ell^e(u_{\ell,r})/\pi_\ell^e(a_*).
 \tag{P}
\]
Thus each receiver has m exterior and m partner-target candidate directions.

For each ordered distinct star pair (target t, source s), q_s=a*⊗v_s is a true B tangent direction at star t, and subtracting the C replacement by h_{*,t} at star s gives a true central star-star relation. Move the stars' D vectors by \(\tau\omega\mu_t E_{e_*}\) for one fixed receiver e* on an old assigned edge (possible since a≥3), distinct constants μ_t. Its first derivative into e* is
\(\omega(\mu_t-\mu_s) q_s\otimes h_{*,t}\)
in that receiver. Divide by ω and the nonzero \(\mu_t-\mu_s\), then after projection its row function is
\[
 v_{\ell,s} H_t(\ell),\qquad s\ne t. \tag{X}
\]
There are m(m−1) such directed relations. Moving stars by ω also perturbs the other source relation derivatives, but the proof takes the ω→0 coefficient limit first for this new family (after η is fixed); other rows are continuous at ω=0. We do not assume their images are unchanged at ω≠0.

We show that for receivers e≠e* the 2m functions (R),(P) are independent, and for e=e* all m(m+1) functions (R),(P),(X) are independent, on the remaining one-dimensional row coordinates. This will deliver the other constants in the rank count.

### Nonempty generic rank conditions in the same physical H marks

We have \(B=b/\Delta\ge2m(m+1)\). Choose one representative row from each of floor(B/2) alternating cluster positions so that its participating sets (own entire cluster and predecessor row) are mutually disjoint. Explicitly number rows 0…b−1 and cluster them by residues mod B. Choose the rows \(1,3,5,\dots<B\) within the first group of B rows. Their own clusters are disjoint odd residues, and their predecessor rows lie in the distinct preceding even residues. Thus each selected row uses its full cluster and its old predecessor row disjointly from all other selected rows. At a chosen target row ℓ the covector \(L'_{e,\ell}\) is determined, up to nonzero scaling, by an independent list of K old physical differences (on rows ℓ and σ^{-1}ℓ) plus m new transferred H differences (on the other rows in its cluster). All these m other rows are different from both old rows, because clusters are nonadjacent under σ. Within one such list all listed differences can be assigned a basis of any prescribed hyperplane of H by setting receiver baseline marks in the used rows to zero and prescribing independent source marks; rows differ exactly when the list requires distinct inputs. Across the selected rows these assignments use disjoint row-variable sets, so they can be made simultaneously for that one receiver. In particular each chosen residual normal can be ANY desired nonzero covector \(L'\in H^*\), and since the m physical star h_{*,t} are independent its evaluations \(H_t=L'(h_{*,t})\) can be prescribed freely (for an all-zero evaluation choose a nonzero covector annihilating their span, although the witnesses below only need unit-coordinate patterns). Covectors may be represented by suitable nonzero maximal minors; their overall scale does not affect the row independence assertions.

For e=e*, allocate m(m+1) selected rows as follows. For each ordered t≠s assign one row with the evaluation vector \(H=e_t\) and the star B coefficient vector \(v=e_s\). This gives exactly its desired (X) column. For each t assign two rows with \(H=e_t,\ v=e_t\); choose their \(\mu_\ell\) distinct, giving a nonsingular two-row block in (R),(P). No off-diagonal (X) function appears in either of these rows. Thus the square evaluation minor is nonzero. For e≠e*, use the same diagonal two rows per star (2m selected rows). Nonzero denominators \(\pi_\ell(a_*)\) and variable rates allow choosing the needed distinct μ_\ell without conflict with ordinary pairing: these are finite polynomial inequality conditions, and each selected pair of rows may be given differing rates and/or A-normal ratios. The remaining conditions that λ_i differ within each ordinary cluster also hold on a simultaneous open.

Each constructed evaluation minor is individually nonzero on the SAME global parameter space. The witness sparse v rows for this minor need not satisfy the deleted-row Vandermonde conditions, which were independent nonempty opens. Likewise the particular source-block C-matrix witness and different receiver witnesses can choose different row assignments; each proves its own rational-function minor is nonidentically zero in the unconstrained physical h,v,A,λ parameters, so their finite product is nonzero. The residual normal is always computed from its actual physical K+m defining differences; prescribing a normal by assigning those physical marks is the rank witness just proved, not treating the normals as independent artificial variables in the eventual common construction. Source-H-star projected independence, ordinary transfer H rank, old H rank, and coefficient denominator conditions are likewise nonempty opens by the arguments already given. All can therefore be imposed simultaneously.

At this common generic data the actual remaining quotient functions (R),(P),(X) are independent. Across p nonstar receivers they deliver mp exterior, mp star-target relation derivatives, and m(m−1) star-star relation derivatives (the last all into e*), as required.

## 5. Order of limits and full lower-rank lifting

We spell out the sequence to avoid conflating different quotient spaces. At η=ω=0 and actual distinct t_i the old corrected second-order directions span their fixed incoming lists in the old quotient (the one-mark D assignment guarantees invertible transfer matrices). The common physical H parameters determine that old quotient \(\mathcal Q_{e,\ell}\). It is independent of the small cluster parameter ζ when row normals are used to identify the W quotient; only the scalar normal coefficients vary with A frames. Within this old quotient, at ζ=0 the ordinary-star derivative columns rescaled by ζ have the separated transfer directions of Section 3 and define the further 1D quotients \(L'_{e,\ell}\). The rank proof of Section 4 adds independent exterior, star-target and star-star limit directions there. The source rank proof is simultaneously valid. The other projected coefficient formulas are finite at ζ=0 (apart from the specified rescaling of ordinary-star relations). All old A hyperplane/κ conditions are imposed at actual ζ≠0 under the maintained source patterns; no old core formula at coincident t_i is assumed. Consequently choose actual sufficiently small nonzero ζ so the combined quotient rank persists, with the old graph rate assignment at η=ω=0 and the designated leading columns for missing-rate/zero-star-motion families.

Next vary η, keeping ω=0. The old corrected second-order basis is continuous in η and was independent at η=0. The unassigned r0 ordinary-star and star-target derivative columns vanish at η=0, and their leading columns divided by η have the proved missing receiver limits. Retain the star-star derivative coefficients divided by ω evaluated at ω=0 as formal leading columns. The same combined rank minor remains nonzero for some actual small nonzero η (after the stated η normalization). Now fix η and vary ω, turning on the distinct star D rates only into e*. This may change other derivative columns but does so continuously at ω=0; the formerly zero star-star relation derivatives are now exactly the ω multiples whose normalized limits were proved. Thus the combined minor stays nonzero at some actual small nonzero ω. Taking η first avoids dividing any ω-perturbed missing-rate term by a simultaneous zero η. No assumption that the old image or the new transfer spans remain literally fixed after these perturbations is made; nonvanishing of the combined minor is all that is used.

At the resulting fixed parameters use actual tangent columns at τ: old central pivots and actual old corrected second-order combinations divided by τ² have independent limits spanning the old rank \(r_0 S\); add the source star actual tangent columns and exterior star D columns, ordinary-star relation combinations divided by τ, source star-target and star-star actual relation combinations divided by τ (with the already nonzero parameter scalings). Their images in succession are independent by the source, transfer, and constant-row quotient analysis. The total independent count is \(r_0 S+mS\), exactly the number of full affine tangent columns from r0+m actual points. Thus the joint tangent column rank equals \(r_\mathrm{low}S\) for generic τ. Together with the true upper theorem at c0+Δ this proves all ranks under the stated gates.

The proof does not count mere ambient cokernel spanning as independence: the number of independently witnessed new directions is exactly m full tangent dimensions, with each contribution checked in the quotient of the earlier ones. All directions are actual physical tangent-column combinations. The lower case of multiple Hamming-star source fibers, or unequal first two sizes, needs its own constant-direction allocation and is not claimed. No Lean verification.
