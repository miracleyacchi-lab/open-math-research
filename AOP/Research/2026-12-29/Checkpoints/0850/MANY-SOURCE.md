# Positive adjacent-axis shifts: arbitrary admissible source count expands the shift envelope

Status: proposed mathematical supplement to the previous two-source generalized residual-slot proof, independent audit requested. No Lean claim. This removes the two-source limitation under a concrete graph condition, and expands the allowed shift as the number of cells increases. Both true critical ranks proved by the same actual original four-factor construction with multiple physical star sources. Not arbitrary fixed-small-axis Δ.

## 1. New scope and improved sufficient shift/width envelope

Use the sibling notation a≥4, p=d=a−1≥3, Δ≥p, \(m=\lfloor(p\Delta-1)/a\rfloor,\ E=p\Delta-am\in[1,a]\), r0=p²b, c=p(b+d+a−3)+Δ, \(C=K+\Delta+2(p-1)=a(d+a-3)+\Delta,\ S=ab+C,\ K=2s,\ s=p(p-1)\). Let D_div denote the largest proper positive divisor of p (for prime p, D_div=1). Choose ANY integer number g of source cells with
\[
 2\le g\le p-D_{\rm div}.
\]
Use consecutive actual source cells 0,1,…,g−1 (at least one other cell available). Split the number M of stars as equally as possible across g sources, namely \(M_u\in\{\lfloor M/g\rfloor,\lceil M/g\rceil\}\) summing to M. For M=m and m+1 all groups nonempty since m≥p−1≥g. Put
\[
 q=\lceil(m+1)/g\rceil+1,\qquad C_*=mC .
\]
Require exact critical \(bE>mC\), and either
\[
 (q-1)\Delta\le s,\quad q\mid b,\quad b/q\ge 2C_*
\]
or the sufficient no-congruence envelope
\[
 q\Delta\le s,\quad b\ge q(2C_*+4)+(q-1)(q+1).
\]
Then all ranks of (d,a,b,c) have expected dimension. The true lower r0+m and upper r0+m+1 arithmetic is unchanged. The case g=2 is the previous proof. For larger p and g, maximum admissible Δ grows substantially: e.g. prime p gives g=p−1, and the leading condition is approximately Δ²≤g p², allowing growing Δ on the scale p√g under explicit gates. This asymptotic description is not a replacement for the exact inequalities. No assertion for arbitrary Δ at a fixed a.

We detail every place where g changes the physical or linear-algebra argument. All other actual tangent formulas, old common H quotient, source patterns, cluster geometry and ordered scalar limits remain as in the sibling generalized two-source proof.

## 2. Old ordinary transfer and physical sources, graph consistency at assigned mark

Use full other-cell old D graph in p original D cells, p ordinary marks per source row of the original construction. All r0 old columns independent after actual degree-two corrections and common row quotient \(Q_\ell\) dimension Δ, as before because d=p. Set M physical stars across the g actual source cells with same own-source A pattern \(a^u_{i,r}=a^u_r+t_i^u a_*^u\), B-frame coefficient vectors \(v^u_{\ell,t}\), and total M independent actual H star vectors (all in one H). In each source u assign ordinary mark r=1,…,p−1 to actual receiver \(e=u+r\bmod p\), mark p stationary then new η rates as before. Ordinary-star central relation and actual derivative formula is local to the one source's stars, so valid separately for every u. Other old D sources generic. At coefficient cluster limit, m_u or M_u star-tangent relation labels and their assigned derivatives split to cyclic neighbor shifts via Vandermonde row minors. Old global A vector openness for many source A patterns is exactly the same finite intersection argument in genuine A; each source frame independent parameters and each source t_i pattern distinct at nonzero ζ. A cross-pair nonzero \(\kappa\) requires two distinct receiver row normal covectors in its pencil not both proportional restrictions on donor pair; can choose separate source frames generically to satisfy this for one pair, clearing nonzero denominator. Source-star receiver normal scalar nonzero likewise. No fused D factor.

In the shared physical H center, simultaneously prescribing assigned C difference quotient vectors from these g sources requires avoiding cycles among their difference edges. For each fixed ordinary mark r∈{1,…,p−1}, the directed edges \(u\to u+r\bmod p\) with u in source set are a subset of a cyclic permutation's edges. Their components are paths and possibly complete cycles. An entire cyclic orbit of shift r has spacing \(d_0=\gcd(p,r)\le D_{\rm div}\) around the p-circle; its shortest containing arc with consecutive integer labels has length \(p-d_0+1\ge p-D_{\rm div}+1\). Consecutive source set length g≤p−D_div omits at least one vertex of each orbit, hence no complete cycle. This also excludes a 2-edge antiparallel cycle (two vertices of a length-two orbit, if p even). Therefore the actual assigned difference-edge graph for each mark is a forest. For arbitrary prescribed quotient values \(h^u_{i,r}-h^{u+r}_{i,r}\) from all g sources, solve potentials along each forest path (common cell0 baseline set zero on its component, other roots freely). There is no linear consistency loss. This is the exact condition replacing the former two-edge forest. All receiver/row H assignments below consequently remain actual common difference vectors, regardless g.

## 3. General g residual-slot allocation at both rank signs

At a fixed M set h_r=Δ−M≥0. First fill M dimensions of each receiver Q by own source star B (M_e if source) and assigned ordinary-star directions from all other sources (M−M_e). Then h_r residual slots per receiver, total p h_r. Source u's extra unassigned mark carries M_u ordinary-star columns per input.

LOWER M=m has \(p h_r-M=E\ge1\). Choose any specified slot j_* as unused. Match M stars (distinct copies of groups) to different slots other than j_*, source u may not target its own receiver. For one group the allowed count at least (p−1)h_r−1≥M_u: balanced g≥2 implies \(M_u\le\lceil M/2\rceil\), and \(2[(p-1)h_r-1]\ge p h_r-1\ge M\). For any collection containing stars of ≥2 distinct sources, union of allowed slots is ALL ph_r−1 non-reserved slots, ≥M. Hall gives desired matching, equivalently ordinary unit capacity bipartite transport. Thus M_u allocated slots per group, labeled by shifts t=1,…,M_u. The leftover chosen slot can be any receiver e0, source or not.

UPPER M=m+1 has \(p h_r\le M\). If h_r=0 no slots. Otherwise assign ALL ph_r slots to star copies in some source u not their own receiver, source u receiving k_u≤M_u slots: reverse Hall. If a queried slot set lies in just one source receiver e, its eligible stars total M−M_e≥floor(M/2)≥h_r (since p≥3 and M≥p h_r). If in a non-source receiver all M stars eligible. For slots spanning different receivers their union is all M stars; hence all subset Hall inequalities hold. Label allocated group slots shifts 1,…,k_u. Different groups' allocated slots disjoint in both cases.

## 4. Shared projection map, many-source difference compatibility

Use abstract common Q of dimension Δ per target row. For every source u and shift t define \(v_{u,t}\in K^{p h_r}\) equal to that source's allocated unit slot for shift t, or zero when t>k_u. For LOWER k_u=M_u and all groups nonempty. For all sources u≠0 define difference patterns \(d_{u,t}=v_{0,t}-v_{u,t}\). Let W be their linear span over all shifts and u. Supports for different shifts disjoint; within shift t, suppose k_t sources active. If all g sources active, their distinct slot units yield g−1 independent differences. If some source inactive, its vector zero means differences span all k_t active units (including v0 if active, by subtracting inactive reference). Thus
\[
 \dim W=\sum_t k_t-\#\{t:\text{all g sources active}\}
       =\sum_u k_u-\min_u k_u .
\]
LOWER gives \(\dim W=M-\min M_u\le M-1\), so \(\Delta-\dim W\ge h_r+1\). UPPER has \(\dim W\le \sum k_u\le M\), so \(\Delta-\dim W\ge h_r\). This is why many-source actual C differences remain compatible even when ph_r>Δ. The rank estimate uses actual difference patterns, not independent receiver slot copies.

Choose a linear map \(L:Q\to K^{p h_r}\) containing W in its image, projection onto each receiver block of h_r slots surjective; at lower also any other single slot independent of that receiver block. If Δ≥ph_r choose surjection. Otherwise generic Δ-dimensional subspace V containing W has these ranks: rank-completing any specified h_r (or lower h_r+1) coordinate positions takes at most that many new directions modulo W, possible by the just-proved dimension bound; each condition gives nonempty polynomial open, finite intersection. Choose isomorphism Q→V. At h_r=0 no slot map required. Then \(\ker L_e\) dimension M. Assign own source star H projections as independent M_e-vectors in ker L_e, with any prescribed evaluation by one other-slot lower test if needed (its restriction to ker L_e nonzero, and M−1≥M_e since ≥2 groups positive; independence with that evaluation freely realizable as previously proved).

For assigned ordinary-star transfers into e choose basis complement to own-star projections in \(\ker L_e\), split into chunks sizes M_u for every other source u. For each source u its cyclic neighbor subset i=ℓ+t mod n, t=1,…,M_u, gets corresponding chunk basis directions for its assigned mark e−u mod p, other off-diagonal inputs projected zero. The forest lemma realizes ALL these differences in Q.

For extra unassigned mark p at shift t, choose \(z_{u,t}\in Q\) with \(L z_{u,t}=d_{u,t}\) for each source u≠0, z0=0. Set source mark potentials \(h^u=-z_{u,t}\) in Q. At non-source receiver e choose h^e with \(L_e(-h^e)=(v_{0,t})_e\) by surjectivity. Then
\[
 L_e(h^u-h^e)=(v_{u,t})_e
\]
for every source, by L z relation. If e is itself source w, the left side evaluates \(d_{w,t}-d_{u,t}=v_{u,t}-v_{w,t}\); its e-block is again desired \(v_{u,t}\) because no allocated slot for source w targets its own receiver. Thus every receiver and source difference jointly consistent, no duplicated physical source variables. At shift not selected all zero. Actual same H realization across all targets: nΔ independent coordinate forms with common annihilator dim≥s by n=q or q+1 and shift gate; prescribe actual M independent H star evaluations (space annihilating them dim K+Δ−M=K+h_r≥nΔ by same bound M≤s), and any one fixed allowed unused-slot form as sibling. The prescribed assigned and extra differences in Q solve actual cell potentials (forest assigned and explicit extra compatibility above). Set own-row projections zero, lift these coordinate values per actual H graph difference, add independent s common-annihilator basis components per row. Hence E_i rank s and inside its desired quotient kernel. Choose its predecessor free complementary s actual differences in that kernel as before, all receivers' old quotient precise. All parameters shared physical, nonempty whole-cluster witnesses as in sibling.

Cauchy node/rate factors and v matrices show assigned ordinary-star columns plus own-star B independent spanning ker L_e at each receiver row in this witness; each source input's M_u outputs use M_u distinct target rows (cyclic shifts). Unassigned extra family at allocated slots has each active group's k_u distinct target rows per input, so independent for lower k_u=M_u, full-output row rank for upper k_u≤M_u (take a subset of k_u star rows/columns, Vandermonde full row). Distinct source allocations occupy mutually disjoint slots. For generic H no row-wise decomposition claimed, only cluster-wide rank via actual matrix nonzero minors. Lower leaves chosen unused coordinate annihilating main families at witness; upper fills all residue slots, and if h_r=0 assigned+B already fill each Q. Each such determinant is nonempty open on all actual point/path parameters and same physical H marks, jointly with old ranks and star/A rate conditions.

## 5. Lower constant proof with g sources

Main independent count \(mb+m(p-1)b+mb=mab\) unchanged. Remaining constants:
\[
 \sum_u m_u(K+\Delta-m_u)\quad\text{own-source C},\qquad
 2m(p-1)\quad\text{exterior and assigned star-target},\qquad
 m\quad\text{unassigned star-target},\qquad
 \sum_u m_u(m_u-1)\quad\text{within-source star-star}.
\]
They sum \(m[K+\Delta+2(p-1)]=mC=C_*\), precisely the needed mS−mab. All actual tangent/derivative formulas exactly sibling, separately for each source. For lower choose a fixed e* outside source set, available by g≤p−D_div<p.

Use C_* disjoint reserved cluster representatives exactly as sibling, choose any unused receiver/slot via Hall, then realize arbitrary allowed slot form by physical H prescription of Section 4. Source-C tests in receiver u select coordinate basis row v of desired star, all other groups' v rows zero; chosen unused form f ranges over dual H modulo its own group H span, isolates those true C columns. Other tests in a source receiver set its own group's v zero to kill source C. e* tests for each star three diagonal rows of evaluations isolating exterior, assigned, unassigned star-target with independently variable λ,ρ, plus each within-source ordered star pair offdiagonal row to isolate star-star. At all other receivers two diag rows per appropriate star from other groups. In each such test set v/evaluations of ALL irrelevant groups zero (allowed form eval freedom across all actual independent star H marks as proved); no cross-source star-star asserted. Source-C tests first kill all those coefficients, e* kills every unassigned target and its own constants, then other receivers kill remaining ext/assigned. Joint constant determinant nonzero.

Sparse v row witnesses may temporarily fail Vandermonde but unused-slot evaluation kills all main columns at that H specialization irrespective of v; perturb v to full needed rows preserving constant determinant and main rank at these reserved clusters. Use cluster-wide pivot chart for annihilating forms, subtracting row entries against that cluster's pivot inverse; at witness subtractions zero. Other clusters supported elsewhere in ζ coefficient limit. Hence the reserved constant determinant is a nonempty polynomial/rational open jointly with all main cluster minors by irreducibility. No assertion that rowwise quotient remains separated at generic data. Combined independent number r0S+mS, old actual τ² corrected lifts plus true star tangent and τ-derivative columns. Choose ζ nonzero first, then η, then ω (star-star motion only into e*) in previous order preserving minors, then actual τ. Full lower tangent columns.

## 6. Upper and scope

Use M=m+1 stars across same g actual source cells and allocation above, old common Q full row span by own-star B plus assigned transfer plus sufficient extra unassigned. Thus actual old r0S columns plus true star B and necessary derivatives span all residual pΔ b ambient directions. No constant test at upper, η perturb only after ζ (no ω necessary). All rank witness directions true original point-factor tangents. Hence upper at r0+m+1 full, and with lower all ranks for exact stated gates. For Δ violating improved H dimension gate, larger nonconsecutive or cyclic source sets violating forest, arbitrary d≠a−1, arbitrary factors or global AOP no claim.

