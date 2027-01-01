# Positive odd half-density: genuine three-donor common literal bundles, exact group capacity

2027-01-01 JST. New actual mathematical candidate for near-central positive gap q>=2 (also applicable q>=1 under same guards). Uses accepted positive paired polynomial/selected-label two-pole dominance, true low clusters and canonical tall moment kernel of CP0586, and actual two-donor literal proof CP0662. Does NOT alter upper, paper/Lean, or infer all widths from an integer count. First proves a new actual three-donor local block for every n>=3 (d=n−1 even AND odd), then combines with actual old pair allocation on disjoint coordinate sets. Selected group size 3<P (P=2n−1>=5), all low/moment/selected charts retained. Independent mathematical audit required.

## 1. Actual common block of three literal labels from DIFFERENT high targets

In the genuine limiting literal rows (same T then theta limits on true moment kernel as CP0662), a physical high label s of target H has polynomial rows

    Σ_i X_{s,i} h_{lambda_i,s}(u) [ b_{H,1} J_{1,s}(u) G_{1,i} + b_{H,2} J_{2,s}(u) G_{2,i} + b_{H,3} J_{3,s}(u) G_{3,i} ].

Here d=n−1>=2, P=2d+1=2n−1, h from actual paired polynomial p_lambda=(u−lambda)^{d+1}; J actual degree<=d source spare polynomial, and G the normalized actual moment-kernel coordinates. The X row is ONE physical scalar row shared by all three donors. b coefficients are shared across all labels of a target, but independent between actual distinct targets for each donor. We will show: take any three physical labels s_l from distinct actual targets, and P coordinate indices active in ALL THREE donors, set each of the three X rows supported only on these P indices. Their combined P*3 polynomial rows can have a nonzero square minor on all three donors' columns at these indices, on a nonempty actual rank-open.

Use the standard actual selected-label witness with all three node values tending to one common value 0 away from the two poles (choose poles nonzero). The actual source J at that node can be made any prescribed degree<=d polynomial: choose the true source polynomial P_source proportional to N_*+(u−0)J as in prior CP0662; this is one choice PER DONOR, used at all three coincident-limit labels. Although distinct actual label nodes are required at final witness, a nonzero determinant at the common limit remains nonzero for sufficiently close distinct ones, before releasing selected label data through the already proved dominance chart. No simultaneous independent J prescriptions across different labels. Keep P distinct nonzero lambda_i. Then

    h_{lambda,0}(u)=Σ_{e=0}^d gamma_e lambda^{d-e} u^e,
    gamma_e=(-1)^(d-e) binom(d+1,e+1)≠0.

For each donor j transform its P true G coefficients to moments m_{j,t}=Σ_i lambda_i^t G_{j,i}, t=0,…,2d. This is invertible P×P Vandermonde with literal distinct lambda. For label l choose true shared X_i=lambda_i^{k_l}, and donor polynomials J_j=u^{r_j}, 0<=k_l,r_j<=d. Row of output polynomial degree e has for donor j the coefficient b_{lj} gamma_{e−r_j} m_{j,k_l+d+r_j−e} if 0<=e−r_j<=d; else zero. This splits into integer-diagonal blocks by v=k_l+d−e=m−r_j. Row l exists at diagonal v iff v∈[k_l−d,k_l+d], column j exists iff v∈[−r_j,2d−r_j]; its entry nonzero allowed iff v+r_j ∈[k_l,k_l+d]. All other entries zero; actual b variables are only nine scalar entries (three targets, three donors), reused at each diagonal; not independent per coefficient.

### 1a. Even d=2k

Choose shifts r=(0,k,d) and starts k_l=(0,k,d) in that order. Diagonal row and column counts equal. For v<-k only low-start row and high-shift column, edge exists. For −k<=v<0 rows low,middle and columns middle,high; match low→middle,middle→high. For 0<=v<=d all three, match equal start and shift. For d<v<=d+k rows middle,high and columns low,middle; match middle→low,high→middle. For v>d+k only high-start row and low-shift column, edge exists. Outside [−d,2d], empty. Every matched entry has nonzero gamma, so each determinant polynomial in b has a nonzero monomial, because different permutations have distinct b_{lj} products. The product of finitely many nonzero determinant polynomials is nonzero, although the same b shared across diagonals. Thus full square rank for actual generic b. This is an exact symbolic construction for every even d, not finite testing.

### 1b. Odd d=2k+1 (k>=1): actual two-parameter Schur repair

Choose shifts r=(0,k,d), starts (0,k+1,d). Now row and column counts still equal (the intervals are matched by starts being d minus shifts in reverse order). Let b_low=(1,1,1), b_middle=(1,1,T0) with T0≠0,1, and b_high generic nonzero triple. The square frame is singular with exactly one deficient scalar at v=0; all other diagonals invertible on a nonempty common b_high open. Verify: negative diagonals v<−k have only low row/high col; −k<=v<0 have triangular low,middle rows and middle,high cols; for 1<=v<=k low row contains low,middle and middle row contains middle,high, high row only high, so nonzero triangular determinant; at v=k+1 low row contains low,middle, middle row contains all three, high row contains middle,high, so coefficient of high-row middle in determinant is nonzero using low→low and middle→high; for k+1<v<=d low row only low, middle row low,middle, high row contains high, so nonzero triangle. For d<v<=d+k+1 the rows middle,high and cols low,middle have matching middle→low and high→middle, hence determinant as polynomial in high-row coefficients nonzero. For v>d+k+1 only high row/low col. All finite nonzero polynomial conditions intersect; no genericity of b_low and b_middle needed to witness.

At v=0 the block rows low,middle,high and cols low,middle,high are

 [ 1, gamma_(k+1), gamma_0 ]
 [ 0, 0, T0 gamma_(k+1) ]
 [ 0, 0, b_(high,high) ].

It has rank2; actual right kernel vector w=(-gamma_(k+1),1,0) in the columns m_low,0; m_middle,k; m_high,d; left coker row ell=(0,1,-T0 gamma_(k+1)/b_(high,high)). Now make TWO literal perturbations, independent parameters eta,zeta:

   middle donor J becomes u^k + zeta u^d,
   middle LABEL's actual X row becomes lambda_i^(k+1) + eta (constant).

Both are actual allowed degrees/row values. Denote first coefficient matrices A_X, A_J and mixed A_XJ. On w, A_X w=0 exactly: the only new middle-label row occurs at e=d from moments0,k; its two coefficients −gamma_(k+1)*gamma_d and +gamma_(k+1) cancel (gamma_d=1,b_middle low/middle both1). A_J w has exactly one nonzero entry in the LOW row at diagonal v=−k−1, row degree e=3k+2, coefficient gamma_(k+1); all higher-start labels' old windows exclude moment k. That diagonal has a unique low row and high donor column m=k, with original entry gamma_(k+1), so A0 inverse sends A_J w to the UNIT high-donor moment k column. Applying A_X to this correction gives middle-label t0 row e=3k+2, coefficient T0 gamma_(k+1). Direct mixed A_XJ w has precisely middle-label same row coefficient gamma_(k+1). Their coker projections are the row-middle values. Thus the mixed eta*zeta coefficient of the actual scalar Schur complement at the rank-one deficiency is

     ell( A_XJ w − A_X A0^{-1} A_J w − A_J A0^{-1} A_X w )
         = gamma_(k+1) (1−T0) ≠0.

Here inverse denotes on an actual invertible complementary block (all other diagonals and rank2 pivot of the zero block); A_J w is entirely in one such invertible diagonal, A_X w=0, so the displayed computations are on true image. The first-order kernel→coker terms vanish. Even if other pure second terms existed, this independent mixed coefficient proves determinant polynomial not identically zero. Thus for some genuine finite eta,zeta nonzero the square block invertible. This is not merely a rank increase in a detached derivative matrix: scalar Schur complement of actual literal matrix with invertible complement and two independent actual parameters. It establishes all odd d as well.

The actual same-source J polynomials may have common roots at these witnesses, and some coefficients may be zero; we only test a determinant nonzero, with generic coprime/nonzero and allowed raw charts later by finite open intersection. At actual finite distinct selected nodes s_l sufficiently near 0, true J_{j,s_l} from the SAME source polynomial near the chosen common J, true h arrays vary continuously and nonzero block determinant persists. Selected-label two-pole dominance permits this actual rank test and subsequent generic nodes/X together with left physical data. Distinct three high targets essential for the independent b rows; we never assign independent b to labels of one target. `replay.py` corroborates fixed d=2,3,4,5 actual shared-X, common-J frames over GF1009, determinants573,24,657,100; mathematical proof above covers arbitrary d. No rank extrapolation.

## 2. A true three-extra donor group using triple+pair allocation

Use old accepted positive half notation for a=2n+1, A=n+1, d=n−1, P=2n−1, F=(n+1)P, g=nP, r=h+n b' with oriented b'=c_sort,c'=b_sort; K=Ac'−r,E=K−g,f=c'−2K>0,C=g+f,T=C+F. Conditions of actual positive paired module and parent low/selected true chart (in particular K>Af,E>0) retained. The letter C here is literal moment-chain count, not sorted dimension. One group has THREE actual extra low donors, H high targets with dedicated donors. Choose moment assignments

    D1=D2=floor(H/3), D3=H−2 floor(H/3),
    H>=6, D3<=floor(E/C).

Then all D_j>=2, true canonical moment normalized kernels are prefix sets with sizes R1=R2=R=E−C D1, R3=E−C D3≤R. Moment assignments need not balanced to differ at most1: parent exact tall moment kernel only requires actual nonnegative chain lengths given D_j<=floor(E/C); all designated targets in each donor's list distinct, true interpolation. Low cluster of 3 extras and each dedicated set D_j split in clusters2/3, exactly prior accepted selected-group low arrangement. For every high target use its dedicated moment pair as before (chosen extra donor has (0,1) pole values, others zero); add true spare polynomial Tlarge b_(H,j) N_*(u) to ALL THREE extra donors. This is legal degree2≤n−1, zero at both poles, no change to actual moment constraints. Same shared scalar b per high target and donor across its labels, same J actual source polynomial, same literal kernel basis as prior. We now choose label allocation on their true shared G coordinates.

Let L=(n+1)H literal labels, k=min(floor(L/3),floor(R3/P)), L'=L−3k, R'=R−P k. Sufficient exact group condition:

    H T <= 3E,   and either L'=0 or 2R' >= P L'.

Allocate k triple blocks, each P distinct ACTUAL common coordinates in all three donors, disjoint between blocks, 3 labels per block from distinct high targets. Such label partition can be chosen by ordering physical labels cyclically by their target index repeated n+1 times, take consecutive triples; H>=6 ensures distinct target labels in each. Each triple block has full row rank by §1, X rows supported only its actual P indices. On remaining L' labels use two-donor pure-spare pooling for donors1,2 only, after removing ALL triple coordinates. Their available coordinate sets are equal prefix sets minus removed coordinates, of size R'. The stated 2R'>=P L' implies R'>=(n−1)L', choose all pair pivots disjoint then singletons/doubled common coordinates exactly CP0662 actual rank. The remaining labels are a consecutive suffix of cyclic high-target order, no label multiplicity exceeding ceil(L'/H)≤ceil(L'/2) if L'>0; hence doubled labels can be paired from different high targets (for even L', each multiplicity<=L'/2; odd permits one singleton). For L'=1 use singleton in the usual pair setup (still pair pivots on n−1 common coordinates, one additional single col); no one-donor-only literal claim. If L'=0 skip. Third donor columns not selected on this remainder; they can be ignored, true X rows do not need zero b_3 because no such selected columns there. All selected triple and remainder pair columns use DISJOINT coordinate indices, not merely disjoint columns. Thus no cross-label-block leakage. Triple determinants and pair coprimality etc are nonempty actual opens on the shared full selected scalar-node/source/b tuple, even if a high target's b appears in several blocks: every individual block proof uses distinct labels' independent high-target b only as indicated, and shared X rows are genuinely free coordinate rows. Joint finite intersection, no independent per-label donor coefficients assumed.

The actual selected-data count q_sel=(2n+1)H+3n ≤3(2n+1)E/T+3n ≤3E/P+3n<K since P>=5,E>0. Thus earlier actual positive two-pole joint selected-data dominance (and low reserve) applies exactly for 3-extra group; no larger group claimed. Moment equations unchanged by all spare additions. True full literal row + moment + low row rank and parent high conormal lift at finite nonzero parameters give actual full group contribution. All groups same as parent block incidence and common full physical tuple. This is a genuine three-donor geometric grouping, not previous pair+singleton.

A simpler sufficient consecutive capacity interval is

    H>=6, H T <= 3E−(P−1),  E F >=2 C T.

Indeed D3≤H/3+4/3≤E/T+4/3 ≤E/C since E/C−E/T=EF/(CT)>=2. Total literal column slack S=3E−H T>=P−1. If k=floor(R3/P), residual unused third R3−P k<P, so 2R'−P L'=S−(R3−P k)>=0. If k=floor(L/3), L'<=2; for L'=0 done, else 3R'>=2R'+(R3−P k)=P L'+S. For L'=1 implies R'>=ceil((2P−1)/3)>=ceil(P/2), and L'=2 implies R'>=P, so pair condition. Thus simple integer cap3=floor((3E−(P−1))/T) with minimum6 suffices; or exact k/rem guard may improve. No H divisibility assumed. For A=n+1 row dimension R=A−n=1 used crucially in local polynomial degree d=n−1, not broader A≥n+2 claim.

## 3. Exact prescribed odd near-central lower consumer beyond the old parity plateau

For odd a=2n+1>=7, sorted b>=a,c=b+a−2+q,q>=1, define r literal floor abc/(a+b+c−2). Orient b'=c,c'=b. Use EXACT finite chart values

    h=r−n c, K=(n+1)b−r, f=b−2K, g=nP,
    E=K−g, w=K+f, C=g+f, F=(n+1)P, T=C+F,
    z=c−h, e0=z−h, Delta=abc−r(a+b+c−2).

Identity zE−hw=hF+Delta, equivalently e0 E=hT+Delta, holds algebraically for any such r, not requiring the quarter-grid plateau. The accepted parent actual positive-f module needs its FINITE hypotheses (f>0,K>Af,E>0,r=(2A−1)K+Af,c'=2K+f,w=K+f and exact counts; positivity h,z,e0); these are checked directly. Fixed f in previous eventual theorem only used to ensure these finite chart thresholds eventually, not assumed as a free asymptotic rank implication here. Apply already accepted parent chart exactly under these conditions. No conclusion if they fail. In particular q variable allowed only where those same finite geometry hypotheses are verified. No old wide/square theorem replacement.

For e0 odd>=3, take ONE new triple group, p=(e0−3)/2 ordinary two-extra groups (or previous various even mixed bridge groups separately, without modifying their hypotheses). With pair-only remainder define H2min=max(4,ceil(C/(n+1))), cap2=floor(2E/T), H3min=6, cap3=floor((3E−(P−1))/T). If

    E F >=2 C T, cap2>=H2min (if p>0), cap3>=6,
    p H2min+6 <= h <= p cap2+cap3,

then distribute the exact h high targets across these groups within integer intervals. Pair actual CP0662 moment/low/pool conditions all implied by EF>=CT and stated minimum/cap; triple by §2. Group donor/target sets disjoint, actual selected-rank opens common by parent dominance; this proves actual true floor. e0 even retains old pair-only/bridge routes. More sharply one may check triple exact k/rem for its assigned integer H instead of cap interval, but no negative result from this listed strategy counts as defect. This is actual new group route; do not claim formats previously solved by other strategies as newly closed. For strict c<(a−1)(b−1), inherited earlier complete H3 PAPER ceiling (pinned proof source in project, not independently re-audited here or Lean) gives all-rank conclusion as distinct dependency if consumed. This note itself proves lower only. No official submission/PR.

Selected examples (arithmetic gate only; no raw tensor sweep, not asserted globally novel formats): for (a,b,c)=(7,288,295), q=2,r=1011,h=126,K=141,f=6,E=126,C=21,T=41,e0=43,p=20; cap2=6,H2min=6,cap3=9. Actual group assignment twenty pairs H=6 and one triple H=6. Old pair+singleton list fails singleton cap floor(E/T)=3 < Hmin=6. This new true route meets finite gates. Other small examples can be verified by literal integer formula.

Source anchors: CP0662 a.k.a. AOP-HalfNearSquare-PositiveF-TwoExtra-PureSpare-LiteralPairPooling-ExactCapacity.md blob9b8eecb8b4b733dd1e232b76c0d89c10077c1128 independent Audit0662 blob988e3a8bdbdc02a23cdea5b660936e4341d977cc; accepted parent AOP-2-HalfNearSquare-PositiveBoundedF-SelectedLabelDominance-DualArrow-ActualLiteralShift.md blob129f32d240a4c7d54768c5340930eab958e6b0f5 and CP0586 prior independent audit; immutable branch reference per old envelope 4eea452d770d5cd52fc29847ee5d939fe6123307. This new proof requires independent audit, particularly odd-degree Schur signs, actual selected labels/distinct targets, finite non-plateau conditions, and triple group moment allocation. Local GF fixed corroboration only.
