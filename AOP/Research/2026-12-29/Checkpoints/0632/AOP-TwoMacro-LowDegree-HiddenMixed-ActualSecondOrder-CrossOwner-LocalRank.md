# Actual second-order hidden MIXED source transfer to LL; joint local maximal rank

A new true local geometric construction for low-degree P≤C, not a global affine upper. Applies when C>P and there are hidden directions at col-mixed sources (transpose as appropriate). The previous coordinate first-order observable bound P−1 remains valid and cannot be ignored. We show genuine hidden directions can create LL outputs at second order together with actual high scalar tests, on the same physical marks. A later global packing/Schur must account for other first-order source rows; this note does not establish it.

## 1. True coordinate incidence and hidden source

Fix genuine small product W ambient M=P+Q, projective C+1, P≥3,Q≥C+2,C>P. Actual coordinate macro graph with highrow degrees P, highcol Q, lowrow P−1, lowcol Q−1, no LL edges; each special highrow touches exactly one lowcol and all other P−1 neighbors highcols. Assign independently generic actual W pure marks w_f to occupied cells (actual projective product charts). Let R_i span pure labels in macro row i, C_j in column j. All literal distinct generic pure groups up to M labels independent as true pure products span W; tangent+foreign pure labels direct up to ambient room (choose independent pure labels successively complementary to tangent at fixed own point; common finite opens). These use no generic arbitrary-subspace premise.

Let e=(i,j) with i highrow touching lowcol j, a genuine col-mixed source. Its coordinate tangent relation space K_e dimension C−1. Hidden subspace H_e consists of relations with all P−1 foreign same-row radial coefficients zero. Thus a hidden relation x is exactly
    t_e + Σ_{f≠e in col j} c_f w_f =0,
where t_e lies in actual affine W tangent T_e (dim C+2), and c_f are true coefficients of A-axis tangent arms from same-col foreign marks f toward row i. This identifies H_e dim C−P (T_e + Q−2 foreign distinct pure radials saturates W generically), t_e determined by c. For any nonzero x, support among foreign c_f has size at least M−C−1≥P+1, by actual generic directness of T_e and any ≤M−C−2 foreign radial lines. This is a statement on every vector at one generic actual point, finite subset opens, not merely generic x support.

Fix an empty LL cell (r,s) with r lowrow and s lowcol DISTINCT from j. Then (i,s) empty mixed and (r,j) empty LL, R_i⊕C_s dimension P+(Q−1)=M−1, R_r⊕C_s dimension M−2. Distinct true labels by emptiness. Let F=W/C_s. R_i embeds in F as hyperplane (dim P, F dim P+1). Any ≥P+1 foreign pure labels of col j have images spanning F because C_s labels are disjoint, actual union of M labels generic independent (even if row i/e own present, f≠e). Moreover the P−1 highcol labels of R_i other than e are outside R_r+C_s, and ANY TWO project to independent lines in W/(R_r+C_s) (dim2) by the same true union independence. These conditions simultaneously hold generically on actual pure factors.

## 2. Real two-axis motions and explicit coordinate preimages

In actual affine tangent matrix J use variable marks a_e,b_f in the two macro coordinate factors; initially a_g coordinate of its row, b_g coordinate of its col. Vary only a_e toward lowrow r by scalar α (a_e=e_i+α e_r); vary b_f for all marks in lowcol j toward lowcol s with independent scalars β_f (b_f=e_j+β_f e_s). Leave other A/B marks fixed. Tangent columns are actual independent derivatives in each factor; use fixed coordinate vectors for A/B derivative directions and true fixed W tangent basis. All equations below are coefficients in α and β (degree at most one of each), not assuming hypothetical matrix entries.

For hidden x relation above, first-order α displacement is α t_e at (r,j), which lies in C_j ⊂ coordinate J0 image. Cancel exactly by adding α c_f times the actual A-arm columns from f∈col j, f≠e, toward row r; coherent because t_e=−Σ c_f w_f. First-order β displacement is at (i,s) the vector
    z=β_e t_e+Σ β_f c_f w_f
      =Σ(β_f−β_e)c_f w_f.
Its true quotient in W/(R_i+C_s) is the original mixed-high scalar test. When that scalar zero, z decomposes uniquely as z_R+z_C with z_R∈R_i,z_C∈C_s, with z_R=Σ_{g in row i} d_g w_g. Cancel exactly by subtracting the corresponding B-arm columns from row i marks toward s with coefficients d_g, and A-arm columns from col s marks toward i with coefficients from z_C. All these are genuine available original tangent columns. Both first derivatives thus canceled in J0 image on this hidden x under the stated one high scalar constraint.

Now compute actual αβ coefficient at LL (r,s) of the relation with these first-order corrections:
- core tangent e gives αβ_e t_e;
- added α A-arm f contributes αβ_f c_f w_f;
- β correction in B-arm g gives −α d_e w_e only for g=e (only a_e moves);
- β correction in A-arms from col s has no α contribution (A derivative fixed basis, col s marks distinct from e).
Hence actual cross term after projection to W/(R_r+C_s) is
    α [z−d_e w_e] = α [z_R−d_e w_e] mod R_r+C_s.      (∗)
This explicitly computes J0 coordinate elimination contribution (no hidden assumption of invariant scalar kernels). It is an actual second-order local output, not claimed canonical modulo further FIRST-order global transfer image; later quotient requires genuine rank conditions.

The α and β preimages were chosen inside their own coordinate cell images, using independent pure row/col bases at empty cells, so no arbitrary preimage choices. A perturb affects B-arms of e and its W tangent; B perturb affects A-arms and W tangent of marks in col j. No omitted two-axis derivative term: tangent matrix is bilinear in these two base coordinates. Ordinary radial duplicates can be discarded by fixed pivot basis; the relation x and corrections use only pure radial A/B arms and affine W tangent, actual columns.

## 3. Joint local high scalar and LL map on any hidden subspace

Choose a fixed linear splitting F=R_i⊕line (using the actual embedded row span). Define linear map
    L:F→ W/(R_i+C_s) ⊕ W/(R_r+C_s)
by first coordinate natural quotient, second project to R_i along line, remove its w_e coefficient in actual row basis, then project to LL quotient. L is onto (one high scalar + two LL dims): first coordinate onto, on R_i kernel first coordinate, second onto by genuine two independent highcol radial projections above. If first coordinate of z zero, second coordinate is exactly (∗)/α. This linear extension away from high kernel is a bookkeeping device, not an asserted physical second-order output there.

For each nonzero x in H_e, β→z mod C_s onto F: set β_e=0 and vary independent β_f with c_f≠0, at least P+1 such images genuinely span F. Thus β→L(z mod C_s) onto all 3 coordinate outputs FOR EVERY fixed nonzero x. This is stronger than separate marginal nonzero and is actual on shared W data.

Let E⊂H_e be any fixed linear subspace, possibly previously selected genuine hidden constraints (independent of these currently free β motion parameters). For any selected subset of the above three output rows (or any surjective linear projection), family x↦L(z) is a linear map E→C^t depending linearly on β, pointwise surjective in β for every x≠0. Standard elementary incidence proves generic optimal rank min(dimE,t): if t≥dimE, for each projective [x] nonzero the incidence L_β x=0 has codim t in β space; total incidence dim ≤dimβ+dimE−1−t<dimβ, so generic injective. If t<dimE, restrict to any fixed t-dimensional subspace and obtain injection there, hence onto. This uses actual β-parameter dimensions and true generic base intersections, no arbitrary family rank inference.

In particular take actual high scalar plus one or both selected LL rows. With generic β the high scalar rank1 (when E nonzero), and on its true kernel the two second-order LL rows have maximal possible rank (subtract high rank from joint rank). This explicitly permits using hidden directions inaccessible to first-order LL row observability.

## 4. Multiple destination lowcols for SAME hidden source

Choose distinct lowcols s_1,...,s_t all different from j, and one prescribed lowrow r_k per s_k. Allow actual b_f=e_j+Σ_k β_{f,k} e_{s_k}, independent group variables by k, and allow a_e=e_i+Σ_r α_r e_r with fixed nonzero α_r at prescribed rows. At first order the β high rows (i,s_k) distinct, all corresponding first-coordinate constraints. α first derivatives in C_j at each (r,j), preimages as §2. Actual αβ correction for chosen cell (r_k,s_k) is exactly §2 independently in β group k and α_{r_k}. Other cross cells may also receive outputs; only selected projections asserted. For each nonzero x, the combined map in β onto the direct sum of its high-scalar and chosen one/two LL outputs follows from independent destination β groups and genuine pointwise onto §3. Thus the same projective incidence gives joint maximal rank on fixed E, and if dimE≥t the t high scalar tests rank t; after imposing them, maximal projected second-order LL rank min(dimE−t, number chosen LL rows). If dimE<t, only generic joint rank, no claims of surviving hidden vectors. All genuine Q−1 col source labels and shared W factors fixed throughout this local simultaneous argument.

## 5. Exact scope and remaining global obligation

This bypasses first-order P−1 LL cap for hidden col-mixed directions only via genuine second-order cross motions *with additional first-order high constraints*. It requires s≠j and actual row i touches only one lowcol, generic true pure/tangent directness, selected E independent of new β groups. It does not assert arbitrary same-destination multi-owner β independence (β shared across all sources of same lowcol), or that these outputs survive quotient by earlier global HH and mixed first-order transfer. Full upper would need actual first-order maximal-image chart, a simultaneous allocation of hidden source constraints and target LL rows with genuine physical parameter separation (or new coupled rank proof), and the global second-order Schur after removing earlier pivots. Individual local pointwise onto cannot substitute for this. No full affine upper or AOP closure; exact local lemma for later use.
