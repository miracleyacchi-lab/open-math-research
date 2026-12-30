# N=1 full all-literal mixed rank from spare β aggregation (no slack)

30 December 2026 JST. This combines the exact spare β aggregation theorem with the established arbitrary-gcd active-torus right witness and physical literal bins. It removes the slack/whole-group boundary condition of the earlier N1 subfamily for a more restrictive but explicit large-k channel gate. It proves actual expected tangent rank, both signs, including perfect critical pairs within the stated budgets. It remains a partial min3 classification.

## 1. Exact scope

Use the N1 actual mixed unequal Gale chart and dimensions of `AOP-2-A3-N1-SpareBeta-WholeGroupLiteralSlack-ActualMixedRank.md`:
    b,c<=r<=2b,2c; p0=r-b=ku+h,u=2b-r,k>=1,0<h<u;
    q0=r-c,v=2c-r; kq0<v<(k+1)q0; Δ=v-kq0;
    q0=Δ+R (N=1),0<R<Δ; s=Δ-R; z=u-h=m,1<=m<=h;
    ℓ0=2k+1,ℓ1=2k+3,P0=k+1,L=P0+2,D0=(L-1)+1,D1=D0+L-1;
    r=ℓ0m+ℓ1h=D0s+D1R;
    k0=floor(s/R), S=s-k0R>0, H0=h-m-k0m>0.
Take either previous exact right-side construction:
(A) uniform cyclic-convolution P_ch=k0+min(R,ceil(R/S)+1) with residual pole count<=D0;
(B) three-pole tall-left-pencil, k0>=1,P_ch=k0+2.
They are consumed as right-side rank witnesses with arbitrary coefficient matrices (not their earlier source-redundancy left lift).

If H0R>=mS and P_ch<=k, W derivative injective yields actual full-column rank by the prior arbitrary-β evaluation freedom. No following literal gates needed. Otherwise set
    m_A=ceil(H0R/S), d_A=m_A S-H0R (0<=d_A<S), t=m-m_A.
Assume
    S>=ℓ1, r>ℓ0+ℓ1,
    1<=P_ch<=floor((k+1)/2)-2,
    hℓ1>=d_A+(t+2)ℓ1.
Use the explicit degree D_agg from `AOP-2-A3-N1-SpareBeta-ActualAllTargetLiteralAggregation-TwoOrientations.md` with p=P_ch. Define
    M0=2(D_agg+2)+1.
For t>0 require m>=t M0, and each inactive bin length can be at least M0ℓ0+ℓ1. In column-full orientation choose t bins length S; in row-full choose balanced integer bin lengths floor((r-d_A)/t) or ceil, totaling r-d_A, all <=S; require their common minimum >=M0ℓ0+ℓ1. (If t=0 no such bins: target label gate forces column-full.)

Then true expected original affine tangent rank at literal r follows. NO actual signed slack lower bound (r can equal d_A+tS, i.e. perfect expected dimension). Target groups now have FREE CENTER, source groups free-first or free-last as required by aggregation lemma. They remain physical contiguous root blocks with adjacent pairs. Right Fourier chain ordering independent.

## 2. Physical bins and source reserves

Take the active interval of EXACTLY d_A consecutive target labels, then t inactive consecutive intervals, just as in the earlier all-target-array bin theorem. Target groups may STRADDLE any boundary because full aggregate spare literal control is now proved on inactive coords. Source groups must not straddle a counted inactive bin. Every inactive bin reserves M0 complete source groups. This is the same feasible reserved-block layout as the previous N2 dual-role proof: begin with enough target groups to cover d_A labels (spill to next bin); at each bin consume previous target spill (<ℓ1), place its M0 reserved source groups (fits by length >=M0ℓ0+ℓ1), then fill with nonreserved complete source groups while they fit, otherwise one whole target group bridges boundary. Keep future reservations intact. Before nonreserved sources exhausted, at most one target group per boundary plus the active initial target block has been spent on fillers; hℓ1>=d_A+(t+2)ℓ1 ensures a group available whenever needed. Once sources exhausted, total label count gives sufficient target length for remaining bins. In row-full all r labels are placed (if any nonreserved remained after filling all bins, they never exhausted and target filler budget left labels unused, contradiction to used total r); in column-full bins full, remaining groups appended and ignored in selected maximal-column witness. All groups contiguous and physically nonoverlapping.

In each inactive bin choose ONE dedicated source (pure inactive basis role), and assign at least D_agg+2 complete reserved groups each of free-FIRST and free-LAST orientations, using the 2(D_agg+2) others. Dedicated source orientation arbitrary. This ensures that even after excluding one distinguished last-active source each bin has >D_agg sources of BOTH orientations among its assigned source groups. Unused column-full sources may be assigned to any bin role; their literal rows ignored. Target group free node centered with floor(P0/2) left adjacent pairs and ceil(P0/2) right adjacent pairs. Earlier actual nonzero coefficient/Λ opens meet with these choices as established in aggregation proof.

## 3. Actual source basis, W maps, and spare aggregation

N=1 has no lower W shifts and z=m, so K_A=C^m. Any invertible m-row coordinate matrix ℓ' is actual basis. Ordinary η is arbitrary h-by-m full col, true coker C_A of dimension h−m; each pole left response map E:C^h→C_A is fixed onto. Choose m_A active and t inactive coordinate covectors. The t dedicated sources give pure e_bin. All remaining m_A sources are assigned distinct active roles; each also has its physical bin role (outside unused groups arbitrary). If d_A>0 designate one last active source s_A. Choose
    ℓ'_{s_A}=e_{bin(s_A)}+δ e_A,
    ℓ'_s=e_{bin(s)}+δ² e_{active(s)} for earlier active sources,
    ℓ'_s=e_{bin(s)} for dedicated.
If d_A=0 use δ² for all active roles. These m rows form an invertible basis for every δ≠0. As δ→0 ALL counted source literal forms tend to the scalar bin evaluation exactly. No source literal row assigned to the active target interval, which is target-only.

From the prior arbitrary-β injection theorem, on V_s=ker η_s (dimension k) the P_ch independent rational extra-pole evaluations are jointly onto for generic poles. Thus arbitrary desired left W coefficient maps can be realized: lift each through E to h-by-m target row forms, express in actual ℓ'_s basis, and at each pair choose β_W∈V_s with exactly those P_ch scalar evaluations. Actual ordinary η background fixed, these β_W preserve baseline W exactly. Their target literal responses are finite but uncontrolled. All β directions here actual allowed cross coefficients.

Now use spare β∈U_s=ker [η_s; extra-pole evals] from the aggregation theorem. Each such direction leaves both baseline W and ALL chosen extra-channel coefficients unchanged. For each target H, each inactive bin j has more than D_agg sources of both orientations excluding last-active s_A, hence the sum of their actual literal coefficient vectors c_s(U_s) is full C^{ℓ1}. Choose once a linear finite right inverse of this sum map, separately for each target and bin (possible since onto), using only those sources assigned to the bin other than s_A. No fictitious independently variable source coordinates inside c_s: these are actual spare β vectors from the proved row span theorem.

If d_A>0 choose for source s_A at each target one spare β with all its label coefficients c_{A,i} nonzero (individual c_i nonzero on U_s and common open). Add this direction scaled by δ^-1. Its literal contribution at label i is
    c_{A,i} e_A + δ^-1 c_{A,i} e_{bin(s_A)}.
It changes no W map. For every inactive bin coordinate j, prescribe the aggregate spare c vector from its OTHER sources to give:
- zero at labels in active interval;
- one at labels belonging to bin j, zero at labels of other bins (unused labels arbitrary);
- additionally subtract δ^-1 c_{A,i} at EVERY label for j=bin(s_A).
This is possible ENTIRE label-array control by the aggregation theorem. Since its linear right inverse is fixed independent of δ, all these spare coefficients are bounded by O(1+|δ|^-1) for fixed generic parameters. Their inactive contribution is precisely the prescribed one (same e_bin across sources in that aggregate). Their unintended earlier-active contribution is O(δ²)*O(δ^-1)=O(δ), because all used active-role sources other than s_A have the δ² factor; dedicated source has no active role. Thus these spare directions together have literal limit as δ→0:
    c_{A,i}e_A    at active interval target labels,
    e_j+c_{A,i}e_A at target labels in inactive bin j.
When d_A=0 there is no last-active special spare, and prescribe just bin arrays; active collateral O(δ²). This is a genuine simultaneous target literal array limit, with same actual β directions tied to exact zero W evals.

For t=0 use actual pure coordinate basis, no aggregation needed. Column-full active interval d_A enough; spare last-active source has all target label scalar coefficients nonzero on its W-eval kernel, so target active rows alone can fill residual. Extra source/target rows ignored.

## 4. Actual complete literal rank in the limit

Take the previous exact all-gcd active right witness: after W stage(s), final kernel consists of t untouched scalar C^S spaces plus active kernel of dim d_A projecting injectively onto last active scalar coordinate. Modewise torus makes evaluations at EXACTLY d_A consecutive active physical target labels full rank, with no gcd restriction. The coefficients c_{A,i} in the preceding limit are nonzero, so active rows give entire active-kernel dual. Inactive target rows may additionally involve that same active-last evaluation; subtract appropriate linear combinations of the d_A active rows to remove this active component. (If d_A=0 no component.) Thus all target rows in remaining bins are exactly their desired bin coordinate rows modulo already full active constraints; source rows tend those same bin coordinate forms directly.

Each inactive bin uses consecutive physical labels and pairwise distinct true scalar exponents E_n mod r. Hence row-full length B_j<=S gives independent evaluation rows, column-full S labels give full scalar rank, by ordinary Vandermonde. Different residual bin spaces independent. Total literal rank on W-kernel is exactly min(r,d_A+tS). In row-full every actual label counted, including target groups straddling boundaries; column-full all residual input killed. The ideal stacked rank equals min(m s,(h−m)R+r) in original W-kernel after inherited base stages.

## 5. Finite actual lifting and scale order

The right-side active rank witness originally uses arbitrary left coefficient matrices and some common-q/normalized third pole limits. Its nonzero rank minor with ideal literal source rows and controlled target forms persists on a nonempty open of generic FINITE independent extra poles and coefficient matrices. Choose such generic poles/maps, also satisfying the spare aggregation and individual c_{A,i} rank opens (finite intersections). Ideal literal target scalars c_{A,i} nonzero merely rescale active rows, inactive active-collateral irrelevant after elimination, so their actual chosen values do not restrict the rank witness. Fix the physical group order and actual coefficient evaluations. Choose fixed spare right inverses from §3 and take sufficiently small finite δ≠0, so source rows and pure spare literal arrays retain the nonzero stacked minor by their proved limit. No actual plane degeneracy at this finite δ (basis invertible).

At this δ solve desired W maps via actual β_W per pair (P_ch evals onto; E quotient onto). Then add the chosen actual spare β combinations scaled by large finite T. W maps unchanged EXACTLY, because every spare β is in their eval kernel as well as η=0. Normalize target literal rows by T; as T→∞ any uncontrolled linked literal background from β_W disappears, leaving the established spare array. Hence choose finite T giving maximal stack.

Finally ordinary baseline η fixed; scale ALL chosen W-preserving β additions by U. Baseline W is unchanged, while actual target literal and projected Q derivative respectively become fixed ordinary parts plus U chosen parts. Divide corresponding target-literal/derivative rows by U, leave source literal rows fixed; limiting nonzero stacked minor proves finite generic U works. Actual source/target rank charts and denominators retained. The ordinary derivative formula is the true one into W-only coker, and restricted to genuine source own-literal kernel gives the needed derivative. Prior nested physical Q, free-X and conic Gale Schur give expected original affine tangent rank min(3bc,r(b+c+1)). No preservation of all literal arrays during coefficient choices was assumed; they were simultaneously included.

## 6. Asymptotic scope (not all N1)

For fixed compact open N1 aspect stratum, k,β,γ and P_ch fixed away exact integer/reciprocal seams, the earlier slope ledger shows S,m,h linear in widths, t bounded at actual critical ranks, and hℓ1/S>2.5 in the limit. M0 depends only fixed k,p. Hence all source reserve/bin/label budgets here eventually hold. The large-k channel gate is exactly
    k>=2 P_ch+3.
Three-pole option β<1/2 needs k>=2(k0+2)+3=2k0+7. Uniform option β>1/2 needs k>=2(ceil(β/(1−β))+1)+3 (with exact eventual p and earlier right bound automatic in sufficiently large k). Thus this gives both critical signs INCLUDING perfect cases on such open N1 intervals, without the earlier whole-group slack. Small k, near β extremes violating this gate, finite widths and exact seams still genuine. No claim overall AOP closure.
