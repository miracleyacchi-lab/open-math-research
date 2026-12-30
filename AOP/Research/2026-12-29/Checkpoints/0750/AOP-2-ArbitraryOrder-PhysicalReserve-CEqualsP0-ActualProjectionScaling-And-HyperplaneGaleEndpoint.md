# c=p0 endpoint: actual projection scalings and hyperplane Gale repair

30 December 2026 JST. PAPER theorem completing the remaining independent-owner-C endpoint. Combined with the preceding reserve-only and minimal-independent-C sources:

Given true lower physical (a0,k,c) threefactor mixed all-q at p0>k fractional, c≥p0, arbitrary extra factors P,H with A_base=a0kc−p0(a0+k+c+H−2)≥0, ANY u≥1 increase in the first physical factor has true arbitrary-order mixed all-q at r=Pp0. No f/P/width gate. All original lower local gates still mandatory. This note proves c=p0, where own C vectors are a BASIS and both shared evaluation C vectors occur as linear combinations. No assertion of c<p0.

## 1. Generic basis coefficient opens and exact ordinary projections

Use notation of the prior nonintegral-base proof: p0=k(h−1)+κ, h≥2,1≤κ<k,e=k−κ; Q_A=floor(A_base/k),t0=A_base−kQ_A; f=floor((t0+ue)/k),t=t0+ue−kf; Q=Q_A+u(c−h)+f.

As before choose true wordwise A′ rank, common actual x′,z evaluation injecting W′ into U′⊂B* dim t0, pivot restriction fullspark by true owner permutation, and generic own B fullspark. Now each word's p0 true own C vectors z_j are an actual basis since c=p0. The simultaneous actual common C vectors z,ζ have coordinates

    z=Σ_j λ_j z_j,  ζ=Σ_j μ_j z_j

in each word. Require λ_j,μ_j nonzero and all 2×2 minors of the two coefficient rows nonzero within every word. For every fixed own C basis these are nonempty opens on generic z,ζ; if z is already chosen with all λ_j≠0, they are nonempty opens on ζ alone. Intersect actual base opens (dependent on z but not ζ) along with weighted-output rank opens where needed. Finite-word simultaneous feasibility follows irreducibility. In particular no independence of z,ζ beyond basis dimension claimed.

When choosing a private reserve quotient F:C→C^h or C^{h+1}, its value on the true owner basis can be prescribed as arbitrary nonzero scaled coordinate/graph directions. Earlier full B-spanning groups kill the corresponding first columns. Therefore the evaluation of a surviving conormal depends ONLY on the LAST one or two column coefficients of F(z),F(ζ). We do NOT need to force earlier coefficients to zero. This observation permits c=p0 without extra basis vectors.

For any ordinary reserve coordinate e-plane from prior proof (choose κ first-B-basis owners last, partition other owners into h−1 full k groups), assign each owner projected C direction as the designated coordinate vector times nonzero s_j. To obtain actual prescribed surviving eval at z, choose Σ_last λ_j s_j=1. All earlier directions arbitrary nonzero (their columns dead). To instead obtain eval at ζ choose Σ_last μ_j s_j=1, same argument. Every such single linear equation with nonzero coefficients admits nonzero scales even for one owner. Thus F onto, kernel c−h actual external labels, and exact previous ordinary reserve construction at desired eval still valid.

Consequently the entire prior interior/pure-integral pivot theorem (t0=0 or t=0 or 1≤f≤u−1) applies unchanged at c=p0. Its mixed rows use only z and injective ordinary reserve evaluations; actual graph elimination and weighted high-coordinate sets identical, no ζ needed. It also provides the exact baseline independence/upper partial bands in extreme cases. We now repair both extremes.

## 2. Elementary two-eval scale equations

For a selected list of ≥2 owner indices, the generic two rows λ,μ are full rank and every pair independent with entries nonzero. There exist vectors on that list with ALL entries nonzero solving (λ·a,μ·a)=(-1,0), and similarly (λ·s,μ·s)=(0,1): on any chosen pair the unique solution to each target has both entries nonzero by determinant and row entries; for a longer list this supplies a nonzero solution coordinate for each coordinate in the affine solution space, and finite complements of coordinate hyperplanes intersect.

In a graph owner group, prescribe scaled actual C images

    s_j e_last − a_j e_previous,   s_j≠0.

Then their genuine conormal relation is M1(b_j)=D_j M0(b_j), D_j=a_j/s_j. To make last-two-column projections of z exactly (1,0) and of ζ exactly (0,1), require

    λ·a=−1, μ·a=0, λ·s=0, μ·s=1.                 (2)

All dots over the relevant owner list contributing to the last two columns. For a support of at least two indices, a may be chosen all nonzero there and zero elsewhere, with the first two equations on that support; s all nonzero over the full last list solves the other two equations. Then (2) gives exact actual surviving evaluations M0,M1. Earlier full columns remain killed, so there are no equations on their z/ζ coefficients. Onto quotient follows from full earlier groups plus the two independent projected last eval coordinates. This is a physical owner-basis linear map, not independent evaluation beyond dimension.

## 3. Extreme f=0, all except one hyperplane subcase

t0>0, f=0, t=t0+ue<k. Use reserve-only final proof: choose pivot J⊂S size t0, disjoint coordinate reserve e-planes E_i partition S\J. Ordinary reserve axes i≥2 use their eval at ζ (prescribe μ last sum1 as §1). Special axis e_1 uses c−h−1 kernel labels to C^{h+1}; h−1 full group columns killed, κ first-basis owners complementary E_1 form last graph group. Choose nonzero scales s on all κ satisfying (2)'s last two equations. Choose support for a within J∪other E_i outside E_1, containing J and of size≥2 if possible.

If t0≥2, take support J. If t0=1 and u≥2, take J plus one coordinate of E_2 (e≥1), so support still in S and disjoint E_1. Choose a nonzero on that support by §2, zero elsewhere. Thus true special normal M0 arbitrary B*, M1=D M0+w_1, w_1∈E_1, with D nonzero on J and any additional support in S. Prescriptions (2) ensure actual common z and ζ evaluate M0,M1 exactly. Mixed external x′+e_1,z solves M0=−base. Final reserve-only A=Σ e_i,C=ζ gives −D base+Σ w_i, supported S and injective by J pivot then disjoint reserve planes. Baseline Q correct. Same actual weighted coordinate S plane rank proof yields all q.

### Single base pivot and single reserve axis, κ≥3

Now t0=u=1, t=e+1<k, thus κ≥2. If κ≥3, choose a fixed support of size2 in the last κ owner group: the one desired pivot j∈J and another l outside S. Pick a_j,a_l nonzero with λ·a=−1, μ·a=0. On the other κ−1 owners excluding j (at least2), choose all nonzero s^0 solving λ·s^0=0, μ·s^0=1. Set s_j=ε and adjust remaining s linearly from this solution to keep the two equations (their two-row map onto). For sufficiently small ε≠0 every scale nonzero, s_l stays nonzero, d_j=a_j/ε and d_l=a_l/s_l. Thus actual special graph valid with (2). The base line evaluates nonzero at BOTH j,l by actual owner fullpivot.

The final reserve-only image consists of coordinate E_1 and the line D U′ supported j,l. Multiplying a basis of that line by ε, its limit as ε→0 is a nonzero vector in the desired coordinate j. Thus the actual t-plane tends desired coordinate S=E_1∪{j}, with a legitimate rational basis normalization. For fixed actual base tuple and B bases in the weighted-coordinate-S rank open, choose these independent private small scales in every word; the same nonzero weighted minor persists from coordinate limit at finite nonzero scales. We DO NOT assert the limiting zero scale as a genuine rank witness, only the nearby actual labels with all s_j≠0 (all projected vectors and quotient remain physical).

This closes f0 when κ≥3, plus previous cases. Only t0=u=1, κ=2 remains.

## 4. Last f0 hyperplane edge: t0=u=1, κ=2

Here e=k−2, t=k−1. For each fixed word base eval U′ is an actual line generated by w∈B*, w(b_j)≠0 on EVERY own B owner by actual pivot property. We may choose ANY PAIR j,l of the p0 actual owner labels as the last graph group (not necessarily first basis). All other p0−2=k(h−1) owners split into full B groups by fullspark. Normal E is their two-probe annihilator E={v:v(b_j)=v(b_l)=0}. Complete b_j,b_l to a basis from other actual B owners if needed. Choose (a_j,a_l), (s_j,s_l) as the unique solutions to (2), all nonzero. Direct 2×2 inversion gives

    D_j=a_j/s_j=μ_l/λ_l,   D_l=a_l/s_l=μ_j/λ_j.

Thus after the same true mixed x′+e_1,z label, the final reserve-only e_1,ζ eval is the hyperplane E plus line D U′ (nonzero on pair coordinates), whose annihilator normal is proportional to

    n_(j,l) = (μ_j/(λ_j w(b_j))) b_j
                   − (μ_l/(λ_l w(b_l))) b_l.             (3)

Indeed evaluation of D w on this difference is zero; both coefficients nonzero; E already annihilated. The displayed generators use the FIXED actual B and C labels in the chosen word, and fixed base eval line w independent of ζ. Only selecting the pair changes private quotient graph assignments.

### Attainable normal vectors span B in every word

For fixed base tuple and z, write v_j=(μ_j/(λ_j w(b_j))) b_j. The own C basis makes the coordinates μ_j freely variable when ζ varies. The first k own B vectors form a basis and all λ_j,w(b_j) nonzero. Hence for generic nonzero μ_j, these first k scaled vectors are linearly independent and their affine hull has dimension k−1, excluding zero. Vary μ of one EXTRA actual B owner (p0>k) to avoid that affine hyperplane: its nonzero vector line through zero cannot be contained in the affine hull excluding zero. Thus p0 vectors v_j affinely span B on a nonempty open for this word. Intersect these finitely many opens on the one common ζ with the previously required coefficient nonzero/pair-minor opens. Then by (3) the family of attainable pair normal directions spans B in EACH word, despite not being freely generic hyperplane choices. This is the only needed freedom.

### True weighted hyperplane rank via Gale dual, actual multilinear selection

We need q′ external true pure extra-factor weight labels after baseline. If q′=0 trivial; if q′≥P use one pure coordinate word label per word to fill, as prior partial upper. Suppose 1≤q′<P. Choose their actual weight matrix α (q′×P) having every q′ columns independent; for any subset of q′ words, pure coordinate words span its coordinate projection, so each rank assertion nonempty open on the same genuine pure D-label tuple. Then α has rank q′. Choose a basis matrix Γ (P×(P−q′)) of ker α. Every P−q′ rows independent: otherwise a nonzero kernel vector would vanish on that row subset and be supported in its q′-word complement, against α fullspark. All smaller row subsets also independent.

For each word pick one attained hyperplane annihilator n_v from (3). Map on direct sum of their t=k−1 dimensional normal image planes into (B*)^q′ by the actual weight α is F. Its dual kernel corresponds bijectively to B-valued word array φ_v=λ′_v n_v lying in row span of α tensored B (α rank q′ gives injection of inputs). Equivalently

    Σ_v Γ_{v,ℓ} λ′_v n_v=0  for each ℓ.

Thus dim ker F^* = P−rank L, where L has P line columns Γ_v⊗n_v in B⊗C^(P−q′).

For arbitrary generic vectors n_v∈B, this line matrix has rank min(P,k(P−q′)): assign columns to k coordinate basis bins, each ≤P−q′ if subabundant or each ≥P−q′ if superabundant; Γ fullspark gives exact rank. Select one such nonzero maximal minor. It is multilinear in each selected vector n_v, because there is exactly ONE column per word. Each word's actual attainable pair normals SPAN B, so expansion of generic vectors as linear combinations of this finite actual family shows some choice of actual pair in EACH word has the minor nonzero. Choices of quotient labels wordwise are independent after fixing base owner tuple; construct the chosen pair graphs exactly by (2). This is an actual physical witness, not a generic subspace assertion. Therefore dim ker F^*=max(0,kq′−P(k−1)), rank F=min(kq′,P(k−1)). This proves the last f0 edge for arbitrary extra dims P and all q′, no box or divisibility condition.

## 5. Extreme f=u at c=p0

Now t=t0−uκ>0. Use exact prior reserve-only fu construction. Choose S size t and disjoint κ sets K_i whose union with S pivot J size t0. Ordinary axes i≥2 choose coordinate annihilator K_i with eval at z via §1. Special private C→C^h quotient has h−2 earlier full groups, first k graph owners and κ actual extra owners (distinct). On total last k+κ list choose all s nonzero satisfying λ·s=0,μ·s=1. Choose a supported on S∪K_1 among first k graph owners, all entries there nonzero with λ·a=−1,μ·a=0; size t+κ≥2. Other graph entries and extra owner a=0. Scale true projected columns as (2). Thus z eval M0, ζ eval M1; actual equations M1=D M0 with D nonzero on S∪K_1 and zero elsewhere, and κ actual extra owners impose g_l(M1)=0. Normal e because extra probes restricted K_1 invertible by actual B fullspark.

Same u mixed external labels x′+e_i,z solve all M0_i=−base w, ordinary K_i zero and κ special equations independent on S∪K_1 by actual pivot. Final reserve-only e_1,ζ yields −D w, injective into precisely the t-plane supported on S∪K_1 annihilated by κ extra probes; D nonzero scaling on that support preserves the image description. This plane depends only on actual B basis/extra labels, not base graph or λ,μ. Thus exact prior weighted annihilator-plane rank open with balanced S and coordinate K_1 extra witness applies. Actual private maps depend on chosen common ζ but satisfy all equations for the true generic base tuple. All q′ expected.

## 6. Counts and consequence

In every case baseline external count Q per word =Q_A+u(c−h)+f, using f0 special one fewer kernel and one added mixed, or fu u mixed. Actual rank has total residual Pt. True q′ repair gives min(kq′,Pt) from actual shared pure D weights/output evaluations (the last hyperplane case via exact multilinear pair selection). Equation a k c−p0D=kQ+t gives desired all-q rank; deletion gives all smaller-q independence.

The prior c≥p0+1 proof and this endpoint therefore establish complete first-axis reserve enlarged mixed all-q at c≥p0, no extra f/P/width gate, for ANY u≥1, provided lower local true all-q and A_base≥0. Physical p0 owners must not exceed c; c<p0 outside this theorem. No arbitrary-density or global AOP claim. No Lean/H3 changes.