# N=2 dual-role actual source rows: near-minimal channel budget and complete literal rank

30 December 2026 JST. This is a genuine actual tangle of source/target literal and W derivative maps, not generic independently prescribed target arrays. It removes the previous z>=m(ℓ1+P_ch) pure-left literal-preservation budget in the N=2 regime by allocating sources with dual coordinate roles. It applies to the previous full W rank/active-kernel constructions, notably the three-pole k0>=1 theorem. It does not close N=1 or all N=2 (remaining high β and seams).

## 1. Exact scope and right-side theorem consumed

Use the same true unequal mixed a3 Gale setup:
    b,c<=r<=2b,2c; p0=r-b=ku+h,u=2b-r,k>=1,0<h<u;
    q0=r-c,v=2c-r,kq0<v<(k+1)q0; Δ=v-kq0;
    q0=NΔ+R, N=2,0<R<Δ; s=Δ-R;
    z=u-h=h+m, 1<=m<=h.
    ℓ0=2k+1,ℓ1=2k+3,P0=k+1,L=P0+2;
    D0=(L-1)N+1,D1=D0+L-1,r=ℓ0 z+ℓ1 h=D0s+D1R.
    k0=floor(s/R), S=s-k0R>0, H0=h-m-k0m>0.
    B0=k(3P0-1), D=ℓ1((N+1)B0+P0).

Consume EITHER prior right-only construction:
(A) Uniform cyclic-convolution, with P_ch=k0+min(R,ceil(R/S)+1), residual pole count <=D0.
(B) Three-pole tall-left-pencil, with k0>=1, P_ch=k0+2.

Their actual right specialization, active kernel and modewise torus arguments remain unchanged. They give maximal W derivative on full original short-kernel with:
- if H0R>=mS, W injection on all residual columns;
- if H0R<mS, full W rows and final remaining kernel decomposed as t untouched scalar sequence spaces of support S plus active kernel dimension d_A, projecting injectively to its last active coordinate with exact full evaluation on any d_A consecutive labels (including arbitrary gcd).
Here
    m_A=ceil(H0R/S), d_A=m_A S-H0R, t=m-m_A.
In (B) the decomposition describes the nested W1 then W2 rank witness; final finite W-channel sum has the required stacked rank by its previous Schur proof, not assumed identical kernel at a generic finite perturbation. In using these right witnesses the desired independent left coefficient maps were arbitrary parameters BEFORE actual lifting. We replace their previous lifting mechanism here.

Put
    p'=max(P_ch,2), M=max(D+1,ℓ1+P_ch,2).
Require S>=ℓ1, r>ℓ0+ℓ1. In W-injective case assume only
    z>=m p'.
In W-row case assume
    z>=p'(m_A-1)+M(t+1),
    hℓ1>=d_A+(t+2)ℓ1.
For t>0, additionally require:
- z>=t M;
- each chosen inactive bin length B_j can be at least Mℓ0+ℓ1. In column-full choose all B_j=S; in row-full choose lengths floor((r-d_A)/t) or ceil, totaling r-d_A, each <=S (automatic since r-d_A<=tS); require their common minimum >=Mℓ0+ℓ1.
(If t=0 only column-full orientation can occur under the target label gate; no inactive bins required.)

Under these exact conditions true expected tangent rank at the literal r follows. In particular the budget z>=m(ℓ1+P_ch) is NOT required. The construction uses M fixed reserves per inactive bin plus one active group, so its asymptotic overhead is bounded when t is bounded.

## 2. Exact coefficient vector ranks for actual pure pair directions

Fix physical X group ordering with every group contiguous, free FIRST, adjacent pivot pairs. Source groups may be interspersed with targets; all remain distinct rotations of the canonical source block. Choose common generic baseline poles. For each target H and source s, let c_{Hs}∈C^{ℓ1} be the actual pure literal coefficient vector of the rotating-source theorem. Let
    v_{Hs}=(g_{H,s}(ξ_1),...,g_{H,s}(ξ_{P_ch}))∈C^{P_ch}
be the actual extra-Q coefficient vector, with g as in the prior private-source-pole lemma, evaluated at generic P_ch extra poles. Nonzero common pole scalars may be absorbed in later coefficient maps.

For any at least P_ch sources, the v-column family has rank P_ch generically: prior private-source-pole proof gives linear independence of their rational g functions for fixed H; generic distinct pole evaluations have the full possible rank. For any group of at least M sources, the augmented (v,c) columns have full rank P_ch+ℓ1. Indeed |group|>D implies full c row rank ℓ1 by the rotating-source private-pole degree theorem; g functions remain independent on its kernel, generic P_ch evals add exactly P_ch rank there, since |group|>=ℓ1+P_ch. These are finite common nonempty pole opens for all needed groups and targets. NO independently arbitrary c on all m coordinates asserted; only these scalar coefficient vector ranks.

The physical pure pair increment B_{Hs} contributes exactly:
- to entire baseline target literal array, c_{Hs}⊗ℓ'_s times B_{Hs};
- to left row forms at extra poles, v_{Hs}⊗ℓ'_s times B_{Hs}.
The same actual scalar B_{Hs} is used in both. Its baseline W response is exactly zero. The ordinary η baseline contribution is held fixed.

## 3. Physical literal layout with mandatory source reserves

Use the active target interval of d_A consecutive labels and t inactive scalar bins from the prior proof. In row-full use balanced integer bin lengths B_j of the stated sum and bounds, so all literal labels will be counted. In column-full use t full bins of length S; unused rows can follow. At least M complete source groups will be placed in each inactive bin.

Explicit construction when t>0: start with contiguous target groups to cover the first d_A target labels; any last-group spill enters next bin. Reserve M whole source groups for every inactive bin, possible by z>=tM. At the beginning of each bin consume prior target spill (<ℓ1), then place its M reserved groups (fits by B_j>=Mℓ0+ℓ1). Fill remaining bin greedily with whole NONRESERVED source groups while they fit. When a remainder is positive <ℓ0 while such groups remain, place a target group crossing or reaching boundary (ℓ1>=ℓ0). If nonreserved sources exhausted, fill remaining space by target groups until boundary, keeping the reservations for future bins. Continue. The target budget ensures a boundary target group is always available while nonreserved sources remain: aside from active initial groups, at most one such target group per boundary is used before exhaustion of nonreserved sources. If nonreserved sources already exhausted, remaining target count follows from total remaining slots minus remaining reserved blocks. Bound at most d_A+(t+1)ℓ1 target labels used before that exhaustion, with one whole spare allowed. After the last chosen bin, column-full may append extra groups/target spill. In row-full, capacities total exactly all labels after active interval, so all groups and labels are consumed; a hypothetical leftover nonreserved source means they never exhausted, hence target boundary budget left unused, contradiction to capacity=remaining labels. No source group crosses an inactive-bin boundary. All physical X groups remain genuine contiguous root blocks, target groups allowed cross boundaries (their required row controls explained below), Fourier chain order independent.

For column-full source groups outside chosen bins, assign an arbitrary one of the inactive bin roles for their coefficients; their literal rows are ignored in the chosen maximal-column witness. For t=0 the active interval suffices and all source literal rows may be ignored (target budget makes r>d_A).

## 4. Dual source coordinate rows and exact N=2 actual W kernel

Use t inactive coordinate basis covectors e_j and m_A active covectors e_i. In each inactive bin designate its reserved M source groups as DEDICATED, assigned ℓ'_s=e_bin (no active component). From the remaining groups choose disjoint p'-sized groups for each of the first m_A−1 active coordinates, and an M-sized group for the last active coordinate. The budget z>=p'(m_A−1)+M(t+1) is exactly sufficient. Other sources may stay unassigned to active groups. For any source in an active group i, choose
    ℓ'_s=e_{bin(s)}+δ e_i,   δ nonzero;
dedicated/unassigned sources keep pure inactive rows. If t=0 drop e_bin and use ℓ'_s=δ e_i on active groups, leftover sources can be assigned any active covector. In W-injective case simpler: assign p' sources to each of m coordinate covectors (and arbitrary leftovers), no inactive roles or literal target controls needed.

These coordinate matrices have full rank m at every δ≠0. In fact their K_A column span and D_Λ K_A are independent, where D_Λ=diag(Λ_s) with earlier actual distinct Λ_s. To prove this, any relation of their columns corresponds to one degree<=1 polynomial in Λ per left coordinate, evaluated with the row ℓ'_s. At each inactive bin, its >=2 dedicated sources have distinct Λ, so both coefficients of that inactive polynomial zero. Then >=2 sources for each active group give δ times its polynomial zero, hence all active coefficients zero. The t=0 or W-injective construction directly uses >=2 sources per coordinate. Thus dim(K_A+D_Λ K_A)=2m, exact.

As N=2 the actual short W map is simply the h-by-z array η (only degree0 lower edge). Choose its rows to be ANY basis of K_A^⊥, dimension z−m=h: full row; this is an actual choice since each pair's ordinary W scalar η_{Hs} is independently realizable by its pivot perturbation. The long W map adds η D_Λ; it is injective since K_A∩D_Λ K_A=0. Its last block restricted to K_A is an injective L_A. Choosing generic basis of K_A^⊥ makes this any injective L_A up to the obvious GL_h action (transitive on injective maps); no additional lower-shift constraints at N=2. Thus the special dual-role coordinate matrix is genuinely realized at every finite δ, not merely a generic Grassmann substitution. The actual W-only coker C_A has dimension h−m. At generic extra pole ξ the target row response map E(ξ):C^h→C_A is onto, by the earlier infinity-last-row argument, which only uses this exact lower full row and long injectivity. Hence any desired left-coefficient map A_l:C^m→C_A can be lifted to some h-by-m array of target row forms V_{H,l}. All these rank opens meet for generic poles at this fixed actual η.

## 5. Direct solve of shared B coefficients (no literal-kernel reserve on all m coords)

Fix any desired actual left maps A_l for the right rank witness, and after E(ξ_l) lift fix desired V_{H,l,i} for each target H, pole l, coordinate i. These are the INDIVIDUAL scalar sums that the pure B coefficients must realize. For each target independently solve as follows.

For an earlier active group i (p' sources) the active component of its aggregate is
    δ Σ_{s in group i} B_{Hs} v_{Hs}.
Use v full rank to set it to the full prescribed P_ch-vector V_{H,*,i}. Choose any fixed solution, e.g. B=δ^-1 times a chosen v-system solution. This also gives some actual active-coordinate target literal array δ Σ B c, not controlled but FINITE once desired V fixed. It involves only this coordinate among active roles.

For the last active group (M sources) the augmented (v,c) full rank lets one prescribe BOTH its active W pole vector and its ENTIRE ℓ1 target literal vector. Again actual B is finite for fixed δ≠0. Its changes do not touch earlier active coords because source active groups disjoint.

Now each inactive bin may have large unwanted sums (v,c) from the above active groups. Its M dedicated sources have ONLY e_bin coordinate row, and full augmented (v,c) rank. Use their actual B coefficients to cancel those sums and prescribe ANY desired inactive W pole vector and ENTIRE target literal vector on that bin coordinate. They have no effects on any active coords. Thus simultaneous arbitrary W maps on ALL m coordinates, and arbitrary target literal arrays on LAST active and ALL inactive coords are attained exactly, with earlier-active literal arrays fixed by their W solutions. Base maps and tall W1 maps may act on inactive coordinates as required (only FINAL residual W2 map is zero there). No assumption that W maps can be chosen independently of ALL literal rows; the explicit cancellation uses the same actual B scalars. All groups and pole rank opens common across targets; each H uses independent pair scalars.

In the W-injective case only v solves per coordinate group are needed, with no c-control. Generic actual W map injection then suffices regardless target literal background.

## 6. Literal rank with δ and controlled scaling

Choose W coefficient maps (and right pole witnesses/limits) from the prior exact all-gcd active torus theorem, or three-pole variant, so the W+IDEAL literal stack has desired rank. Ideal source rows are the inactive bin covectors, ideal target rows are last-active covector in its d_A interval and the bin covector for labels in each inactive bin. The right proof gave exact d_A active evaluation rank and consecutive-bin Vandermonde independence. If t=0 or column-full extra labels ignored as above. The nonzero rank minor in this product of arbitrary left maps, actual right poles, and literal source/target arrays extends from specialized common-q and normalized-pole right witnesses to generic independent finite extra poles. Its source-ideal values at δ=0 are a nonzero polynomial/minor limit. Therefore preserve that minor for sufficiently small finite δ≠0 with source rows now e_bin+δ e_active. This step is a rank-open assertion in the arbitrary-left-map coefficient space; no actual η limit taken. Fix such δ. Choose the EXACT η basis of §4 for this δ, then choose generic independent poles meeting both the desired rank-minor open and the actual E surjectivity and v/(v,c) rank opens. The desired left maps are arbitrary into a chosen C_A coordinate basis and their nonzero minor does not depend on this particular η representation. Lift them and fix the actual earlier-active group solutions from §5.

For each target label in the active interval, prescribe via the last active group a large scalar T times its desired active literal coefficient, and zero inactive coefficients via dedicated groups. At labels in inactive bins prescribe T times the desired inactive coordinate coefficient, and zero controlled last active coefficient. Unused rows arbitrary. The exact simultaneous solves of §5 permit these assignments label-by-label on all those controlled coords. Earlier-active literal arrays remain FIXED as T varies. Normalize all counted target literal rows by T; as T→∞ they tend exactly to ideal desired target covectors, with earlier-active background disappearing. Source rows fixed at chosen finite δ. W maps fixed throughout. Hence desired stacked rank holds at sufficiently large finite T. In column-full case source labels outside selected bins simply not used in this minor.

These are stacks with pure-B target literal and pure-B Q-derivative parts. For the actual baseline ordinary η background, scale ALL these pure B increments by a further scalar U. The ordinary baseline W map remains exactly unchanged; literal target rows and Q derivative into W-only coker are respectively their fixed ordinary parts plus U times the chosen pure parts. Normalize target literal and that W derivative rows by U, leave source literal rows unscaled. As U→∞ the nonzero stacked-rank minor tends to the one just proved. Thus choose finite generic U giving maximal rank of ACTUAL combined baseline literal map and projected Q derivative. No need to preserve literal maps while changing B; they have been included simultaneously in the rank witness. Source own literal constraints fixed and the actual conic/pole local rank charts remain valid. The Q derivative formula from pure pairs is valid on source own-literal kernel; its rational extension to the W-kernel used in the stack restricts to that same genuine derivative. Ordinary moving source/target correction terms are the fixed background in this scaling.

## 7. True final rank and asymptotic implication

The actual full stack has rank min(m s,(h−m)R+r). In column-full orientation derivative into W-only coker injects the combined baseline literal-free kernel; in row-full orientation the baseline literal map is onto and derivative onto W-only coker after literal restriction. The inherited exact successive physical Q, free-X and conic Gale Schur therefore yield expected affine tangent rank min(3bc,r(b+c+1)). In the three-pole right witness, its internal normalized q2 and U-like small pencil perturbation are completed first in the abstract left coefficient product as proved in that source; then choose the generic independent finite pole/coeff tuple and solve the actual B as above. No rank solely at an impossible pole collision counted.

At actual critical r on a compact open aspect stratum with N=2, 0<β<1/2, γ=1/β−(k0+1)>0, the three-pole choice has P_ch=k0+2=p'. The exact slope limits give
    z/m→1/β+1=k0+2+γ > P_ch.
Also t bounded, S linear, hℓ1/S>2.5 in the limit, M fixed as k,N,P_ch fixed. Thus the weakened source budget z>=P_ch(m_A−1)+M(t+1), enough dedicated reserves/balanced bin capacities, and target label budget all eventually hold uniformly on such compact open intervals. In W-injective orientation the simpler z>=m P_ch also eventually holds. This genuinely covers BOTH critical ranks on those N=2 lower-half reciprocal strata, which fail the previous full-literal-preservation budget. It is not universal N=2: β>1/2 (where k0=0 and the p-channel count can exceed z/m), integer/reciprocal seams and finite widths remain distinct.

The entire specialization of K_A used N=2 critically (single lower W shift η). No assertion for arbitrary N>=3 without additional proof of simultaneous lower-shift rank; N=1 source scarcity also unresolved by this construction.
