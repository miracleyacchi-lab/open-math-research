# Three actual factors: shared multibin variable-column rooms, bounded columns, all reduced rational population fractions

2027-01-01. New mathematical candidate, independent audit required. Extends immutable actual shared-special-column packet proof SHA 5a415a3e8d5ae4bc8a1a846ae6c99b24b93f9f18a9e1463f61be36e90f9f4f71 and its arithmetic consumer SHA 5aec93eaf76916e13c8ce0a8a55c39034690c4c46e78f02ca492571b3ba1801c. It removes the prior restriction beta=1/2 per column and the asymptotic slope 2p/q small. The actual special core columns can now be a FIXED finite number even when both mixed rooms grow linearly. No extra ordinary tensor-rank samples or H3 changes.

## 1. Exact variable-column actual packet theorem

Use the preceding proof §1 notation: true three-factor format (A,B,C), actual radial/ordinary count R≤AB, packet P binary donors of own t≥4 and Q binary receivers of own t-1, T=P t+Q(t-1)≤R, L=A+B-2,H=AB-R, mixed kappa=tL-2H>0, delta=2H-(t-1)L>0. C≥2(P+Q), all remaining R-T owners are genuinely exterior. Choose g≥1 real special B columns with A,B-g≥t. For each special column r choose a positive integer delta_r≡t-1 mod2, put h_r=(t-1+delta_r)/2, and require h_r≤A, Σ_r delta_r≤delta.

For each pair donor D, special column r, choose k_Dr bins, each with positive mode size u_Drb (u for b=1,…,k_Dr), and disjoint subsets of that donor's real owner labels of respective size u_Drb+2. Different columns may reuse donor owner indices; the physical controls remain tied. Put mu_Dr=Σ_b u_Drb and alpha_D=Σ_r mu_Dr. Require
  mu_Dr+2k_Dr≤t; mu_Dr≡t (mod2); alpha_D≤kappa.
Empty bin list allowed exactly when mu=0 (then t must be even). For each special column require
  Σ_D (mu_Dr+k_Dr) ≤ A-h_r,       Σ_D k_Dr≤h_r.              (G1v)
Define fixed and witness-only extra radial counts
  F=Σ_r(A-h_r), E_D=Σ_r [h_r-(t-mu_Dr)/2]
                    = (Σ_r delta_r - g + alpha_D)/2.
These are nonnegative integers, since each delta_r≥1 and parity as above. Require
  R-T≥F+max_D E_D, R-F≤A(B-g).                               (G2v)

Lower finite gate: alpha_D=kappa for each D; all u_Drb≤2Q; each Σ_D mu_Dr≤Q delta_r.
Upper finite gate: Σ_r delta_r=delta; each Σ_{D,b} min(u_Drb,2Q)≥Q delta_r.
Then the actual packet raw-arm map is independent for lower, full for upper. These are precise sufficient finite tests at the ACTUAL R. For general partial gain there is an actual mode-transfer rank at least Σ_r min(Σ_{D,b} min(u_Drb,2Q),Q delta_r), assuming the shared physical conditions (G1v/G2v). Whole rank still needs branch conditions and true local donor/receiver types. The theorem works at any aspect satisfying its integer gates, not just asymptotic or near-perfect.

The physical proof follows; it directly uses previous §§2–6 common pure-label/Schur machinery with the new shared multi-bin conditions justified below. CP0883 exact binary central marked oracle PROOF SHA1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a remains the only marked rank oracle (t,t-1 own labels within A,B-g). We do not assume an arbitrary unmarked three-factor theorem.

## 2. Actual shared bins and true common quotient chart

Use the prior proof's U (dimension A), V_vert plus g independent special V basis vectors z_r, and all packet own V factors vertical. All actual donor row labels y_Di independently variable, independent within each donor. For a fixed column, the selected real row labels in ALL its bins across ALL active donors can be independent simultaneously: their total number Σ_D(mu_Dr+2k_Dr)≤(A-h_r)+h_r=A by (G1v); the bin subsets are disjoint within one donor in this column, and different donors have distinct labels. This is a nonempty open. Intersect for all r on the same donor row product, no constraint requiring same labels independent across two occurrences in different columns. For each bin select first actual index i0; its difference space L_Drb is spanned by y_i-y_i0 for the remaining u_Drb+1 actual indices. By the selected-row independence all difference spaces in column r direct, and all bin base vectors remain jointly independent modulo their sum L_r. dim L_r=Σ(mu+k).

Choose actual K_r in U of dimension A-h_r containing L_r, and require that all bin base vectors remain independent modulo K_r. Such subspaces form a nonempty open of Gr(A-h_r-dim L_r, U/L_r), since the number of bin base vectors is ≤h_r. Choose a basis of K_r and use its pure products with the true z_r as F distinct exterior radial labels. This defines the same irreducible Grassmann/frame-bundle parameterization as previous §2, now imposing joint base independence, allowing different h_r. Together with free receiver labels, free remaining radials and binary owner first vectors, it is one irreducible actual parameter space. Its projections to the freely variable vertical owner labels are dominant (surjective over the stated nonempty donor row opens).

The projected core arms in every bin have identical class since their differences lie in the actual radial span S. For any completion, bin coefficients satisfying Σ_i lambda_i x_Di=0 (two-dimensional actual donor factors) give genuine raw kernel modes for that column; dimension u_Drb because any two x_Di independent. Bin coefficient modes are independent since labels disjoint within column, and different columns correspond to distinct actual B-arm basis indices. Thus alpha_D persistent RAW coefficient modes, not invented projected spaces. Literal coordinate evaluations span every mode-space dual. All x/row/radial charts chosen as in previous proof.

## 3. Actual donor saturation with shared multibin flags

For one designated donor D, use E_D additional exterior radials, b_Dr=h_r-(t-mu_Dr)/2 at column r (counts nonnegative), enlarging K_r to K'_r of dimension A-(t-mu_Dr)/2. Each additional radial is a real row vector times z_r, and these E_D labels are unrestricted exterior labels in the common original parameter space. One-column explicit witness:
- Fix donor D's t actual rows as coordinate independent vectors. Collapse each of its selected bins to one independent quotient basis row; collapse all its remaining t-mu_Dr-2k_Dr rows in pairs to independent rows. There are precisely (t-mu_Dr)/2 quotient basis rows. This defines K'_r, annihilating D's active differences, with every active bin base independent modulo K'_r.
- Choose K_r inside K'_r of dimension A-h_r containing D's active difference subspace; such dimension works by (G1v) and b≥0. Inside K_r choose all other donors' active difference vectors independent of D's and one another, possible since total dimension≤A-h_r. Then freely choose the other donors' bin bases so that together with D's active bin bases they are independent modulo K_r, using total bin count≤h_r. For each other donor, set its selected actual row labels to its bases plus corresponding distinct difference vectors, and extend its remaining t labels to an independent set in U. All selected rows across donors are independent in this column, meeting the actual base-open constraint. This produces precisely the allowed common K_r, and actual K'_r basis extension. No impediment if D itself has no active bin.
- Since each collapsed group has at least two independent actual binary x vectors, all quotient rows filled in donor E_D-split block. Exact special column raw loss mu_Dr (its active coefficient modes).

The K/K' flags and actual row basis extensions form the same irreducible bundles on the single-column open. Each rank condition nonempty by witness; the other column selected-row independence restrictions are dense opens of the common actual row base, and their preimages in the flag bundles dense. Thus all individual special column rank opens intersect, on one common extended parameter space with shared donor labels. We do not simultaneously fix each one-column's convenient choices of other donor rows. This is precisely the open-intersection argument of preceding §3, with the additional genuine bin base independence built into every witness. For vertical count R_D=R-F-E_D≤A(B-g), use CP0883 with genuine t ordinary and R_D-t radial aux; true vertical raw surplus

 t(L-g)-2(A(B-g)-R_D)
 =tL-2H-tg+2Σ_r h_r-2E_D = kappa-alpha_D≥0.

All vertical labels are free physical pure labels over the nonempty donor row opens, so actual vertical full rank and independent radial S witness intersect the special column opens on the same bundle. At this specialization actual rank S=R by direct column+vertical support; it proves the designated donor-fullness nonempty open on the ORIGINAL constrained tuple space where all E_D chosen labels were free. Repeating donor tests as open conditions (not repeating any previously accepted actual computations) establishes simultaneous true donor rank at generic constrained tuple. Individual donor modes exhaust its kernel exactly if alpha_D=kappa.

## 4. Actual receiver cokers, physical Rado, tied physical controls

Take all R-F unrestricted radial labels and every packet owner vertical. Each actual receiver's t-1 true ordinary points with R-F-(t-1) exterior radial fibers has exact vertical independence by CP0883; its raw room delta-Σ_r delta_r≥0. S independent via free vertical pure products and fixed column bases. In special col r the literal receiver B-arms at z_r are t-1 actual pure vectors in E_j⊗(U/K_r) of dimension 2h_r. They are independent generically, yielding coker Q_jr dim delta_r. For a subset J of the actual bin base vectors e_b (all independent in U/K_r), their true output subspace V_jb from E_j⊗e_b projected into Q_jr has exact sum dimension

 dim Σ_{b∈J} V_jb = min(2|J|,delta_r).

Proof: prequotient fixed sum E_j⊗span{e_b:b∈J} has dim 2|J|. Project the t-1 actual independently variable pure vectors to the ambient quotient of dim 2h_r-2|J|; pure products span that quotient, so projected rank is min(t-1,2h_r-2|J|) on a nonempty actual open. Subtract intersection dimension from 2|J| to obtain stated formula. All subsets, columns and receivers tested on the SAME actual tuple. Receiver vertical rank open intersects these because its labels genuinely free vertical and the other donor/Grassmann base unrestricted over a nonempty actual open. No independently chosen subspace approximation.

Now tilt each physical donor split-factor mark x_Di toward each true receiver j by independently variable 2-vector y_Dij. As previously, the actual derivative on bin coefficient vector lambda is class of Σ_i lambda_i y_Dij ⊗ e_b in Q_jr. Since literal coordinate functions span bin dual and E_j⊗e_b surjects to V_jb by definition, the available controls for ONE bin in ONE column realize every linear map to V_b=⊕_j V_jb. Within that column different bins of one donor use DISJOINT physical owner subsets, and different donors disjoint labels; recipient vectors are independent actual coordinates. Therefore for all bins in that single column we can choose their maps independently (but NO independent choice across columns). For a subset J of bins,

 dim Σ_{b∈J} V_b = Q min(2|J|,delta_r).

Actual independent-representatives criterion: given quotas s_b≤min(u_b,2Q) with Σ s_b≤Qdelta_r, every subset of bins has requested total at most both 2Q|J| and Qdelta_r, hence at most the above span dimension. Rado's linear version of Hall (or ordinary vector-matroid transversal argument) gives independent s_b representatives in each V_b; repeated subspaces with quotas are allowed since subsets of their copies are bounded by the full-bin quotas. Choose s_b independent actual coordinate functionals on the u_b-dimensional mode space (any such indices extend to a basis) and assign bin control map to realize these representatives. This gives rank Σ s_b on the actual combined bin kernels. If each u_b≤2Q and their sum≤Qdelta_r, take all quotas and obtain injection. If Σ min(u_b,2Q)≥Qdelta_r choose smaller quotas totaling Qdelta_r, giving surjection. In general the claimed partial rank lower holds by same choice. The rank upper from source/target and the actual sum-output dimensions is consistent with these attained ranks.

Across DIFFERENT columns the controls are the SAME physical y_Dij even when owner subsets overlap. Each single-column required rank is a nonempty open in this one full control array; intersect finitely many opens, rather than choosing arbitrary independent maps per column. On the vertical receiver witness all bin derivatives land only in their true corresponding-column cokers, no vertical contribution. Thus all column gains combine. This establishes nonempty mode-transfer-rank opens in the common actual constrained parameter space. Intersect with the designated donor-fullness and receiver raw-independence opens (§3 and this section), using irreducibility of the shared true row/Grassmann/frame product. The persistent raw coefficients hold throughout. As in previous §5 actual Schur on the quotient by fixed S and the actual tilted split vectors yields a finite nonzero perturbation of the original packet with full lower independence or upper ambient rank. Intersect actual packet rank opens globally for disjoint packet subspaces using previous §6. Exterior labels from other packets may be specialized in each packet's own witness; no simultaneous incompatible fixing of them demanded.

## 5. No-search literal arithmetic allocator in the new packet type

Put tau=t mod2. Choose g with delta≥g if tau=0 and g≡delta mod2, or delta≥2g if tau=1 (delta even). Then split delta into g positive integers delta_r of parity t-1, all differing by at most2; cumulative filling of the even increments gives this exact partition and max delta_r≤delta/g+2. Put h_r=(t-1+delta_r)/2. For lower choose M_r largest integer ≤Qdelta_r with parity tau P; require M_r≥tau P. For upper choose M_r least integer ≥max(Qdelta_r,tau P) with parity tau P. Choose a baseline tau mode for every (D,r). Additional modes are allocated in even increments. Exact sufficient capacities:
- lower: kappa≥tau g, kappa≡tau g mod2, P kappa≤Σ M_r. Allocate each donor exactly kappa, with each column total ≤M_r.
- upper: a_max=largest integer≤kappa of parity tau g; require a_max≥tau g and Σ M_r≤P a_max. Fill each column exactly M_r, each donor total≤a_max.
These allocations exist by ordinary greedy transport of remaining even-increment counts after subtracting all row/column baselines. There is no per-entry cap needed beyond total per column. Empty baseline zero columns permitted for lower. Each donor-column allocated count mu≥0, parity t, can be split into ceil(mu/(2Q)) positive bin sizes ≤2Q, and zero bins for mu=0. Counts mu,k suffice to choose disjoint actual labels within one donor if mu+2k≤t.

The following per-column scalar inequalities guarantee ALL (G1v) and owner caps for this general allocator:

 M_r(1+1/Q)+2 ≤ t,
 M_r(1+1/(2Q))+P ≤ A-h_r,
 M_r/(2Q)+P ≤ h_r.                                          (CAP)

Indeed k≤mu/(2Q)+1 if positive, and each total μ≤M_r. Summing over donors gives total bins ≤M_r/(2Q)+P; a single donor uses at most mu+2k≤M_r(1+1/Q)+2, and total active difference dim ≤M_r(1+1/(2Q))+P. Fractional RHS in these sufficient inequalities are exact rationals, not rounded counts. Column mode capacities yield lower injection/upper surjection conditions since all bin sizes≤2Q, with upper Σ delta_r=delta. For either side additionally require A,B-g≥t and (G2v); safely use Emax=floor((delta-g+kappa)/2). These are a new finite actual test for arbitrary literal inputs, with freely chosen g and no need enumerate all partitions or run numeric Jacobians.

## 6. Uniform genuine all-fraction three-factor families with bounded g

Fix ANY coprime positive integers p,m, q=p+m≥2, and choose odd positive ell with gcd(ell,q)=1, ell<2q/3. This always permits ell=1. Unlike the older fixed-one/two-room generator, there is NO condition ell<q-2p/beta, no restriction p<m, and p,m may both be odd. Use even donor t throughout and DOUBLE the packet sizes P=2p, Q=2m. Choose an arithmetic progression by imposing

 D=qt-m=ell A, B=A+d with d fixed even and B divisible ell,
 C=2qB/ell-A-B+2; n=C/2≡1 (mod 2q).

Exact construction: choose even t0 satisfying q t0≡m modell, possible by CRT (ell odd), set t=t0+2ell k, A=A0+2q k. A parity fixed; B parity equals A. As ell odd and B divisible ell, qB/ell mod2q equals 0 if A even, q if A odd; write z0 that residue. Choose fixed even d with A0+d/2≡z0 mod2q and 0≤d<4q. Thus A+d/2≡z0 mod2q throughout k changes. Impose B≡0 modell by taking k in one residue class (2q invertible modell); k=k0+ell j. B/ell integer, both A,B have same parity, C even, and n=qB/ell-(A+B-2)/2≡1 mod2q. A grows with j. Then S_total=L+C=2q B/ell, ideal 2AB/S_total = D/q=t-1+p/q, and n=qJ+1 with J even. As A grows, C/A→2q/ell-2>1, so sorted A≤B≤C eventually, all three dimensions grow, and strict c<(a-1)(b-1) eventually. Z=(L+2)/q=(A+B)/q is even, since A+d/2≡0 or q mod2q implies A+B divisible 2q.

Both true criticals R_± and actual mixed rooms as in previous general profile source:
 R_-=JD+t-1, R_+=R_-+1, delta_-=pZ, kappa_-=mZ-2, delta_+=pZ-2, kappa_+=mZ.
Parity: t even, both kappa even; delta even here. There are J/2 double packets each P=2p,Q=2m, T=2D literal owners, plus a single correct-sign leftover binary receiver lower or donor upper. The true packet rooms are 4p lower and -4m upper. With Q EVEN and tau=0 all percol M_r=Qdelta_r exactly (no rounding loss); total donor and receiver allocations therefore feasible at both sides.

Let x=ell/q∈(0,2/3) as A→∞. Choose ANY fixed positive EVEN g large enough that

 2p(Q+1)/(q g) < min(x,1-x/2).                             (BG)

Such g exists for every p,m,ell. Since delta even and grows, balanced positive odd delta_r as §5 always exist for this even g at both criticals eventually. For every r, delta_r/A→2p/(qg) uniformly (rounding difference≤2). h_r/A→x/2+p/(qg), M_r/A→2pQ/(qg), while t/A→x, A/B→1. First (CAP) strict in limit by (BG), second because its RHS difference is
 1-x/2-p/(qg) - 2p(Q+1/2)/(qg)
 =1-x/2-2p(Q+1)/(qg)>0.
Third because h_r/A minus M_r/(2Q A) tends to x/2>0. These are strict positive leading coefficients in exact integer affine bounds. A,B-g≥t eventual since x<1 and g fixed.

Here F=g A-Σ h_r = g A-g(t-1)/2-delta/2 = O(A), and Emax≤(delta+kappa)/2=O(A), T=2ell A=O(A). R_±/A²→1-x>0 and A(B-g)/A²→1. Hence R-T-F-Emax and A(B-g)-(R-F) have positive quadratic leading limits 1-x and x; G2v strict for all sufficiently large integer j. Actual all-ranks conclusion then follows §4/5 at BOTH literal criticals, with one leftover same-sign block. No external generic-rank ceiling used.

This proves independent actual nonperfect all-rank infinite threefactor sequences for EVERY fixed rational binary population fractional part p/q∈(0,1), including profiles where the donor/receiver groups are numerous in both directions and the previous linear-g conservative cone fails. It does NOT assert arbitrary prescribed integer shapes pass the profile/packet arithmetic; the finite arbitrary-shape gate is §§1,5. Increasing fixed parameters has no uniform threshold claim beyond exact literal gates (BG is a fixed-profile asymptotic proof, not all p,m at once).

## 7. Explicit high-fraction ray outside the old room cone with exact threshold

Take p=8,m=3,q=11,ell=7, P=16,Q=6, t=20+98j, A=31+154j,B=35+154j,C=46+176j (integers j≥1). Actual D=11t-3=217+1078j=7A, L=64+308j, S_total=22B/7, n=C/2=23+88j=22(1+4j)+1, J=2+8j even, Z=6+28j even. All C≥B and true strict balance for j≥1. True criticals R_-=(2+8j)D+t-1, upper+1, delta_-=48+224j, kappa_-=16+84j, delta_+=46+224j,kappa_+=18+84j. Packet T=2D, rooms lower 32, upper -12. Choose g=20 even, balanced positive odd delta_r (δ≥20). M_r=6δ_r, δ_r≤δ/20+2≤(22+56j)/5. Then:

 - owner cap M_r(7/6)+2≤(164+392j)/5, whose difference from t=(100+490j)/5 is (98j-64)/5>0 j≥1;
 - difference cap M_r(13/12)+16≤(223+364j)/5, while A-h_r≥(193+994j)/10, giving slack [(193+994j)-2(223+364j)]/10=(266j-253)/10>0;
 - bin cap M_r/12+16≤(182+56j)/10, h_r≥t/2=10+49j, positive difference at j≥1;
 - A-t=11+56j, B-g-t=-5+56j≥0.
All conservative fractions exact. R_- coefficients (453,3990,8624), upper+1. Fixed F=gA-g(t-1)/2-δ/2=(406,1988) lower, upper F+1. Emax=(L-g)/2=(22,154). T=2D=(434,2156).
Exterior count R-T-F-Emax at both signs equals -409-308j+8624j²>0 for all j≥1 (evaluate at j=1 and use nonnegative subsequent shifted coefficients). Vertical slack A(B-g)-(R-F)=418+5082j+15092j²>0. AB-R>0, either via ideal exact ratio R≤AB or direct. Thus the new gate applies at each j≥1, not merely asymptotically. The previous fixed-one-room route would require g=delta and could not fit B-g≥t here, since delta grows 224j while B-t grows56j. This is an actual distinct gain; the genuinely high fractional part 8/11 is now allowed.

Independent mathematical audit requested, particularly multiple shared bin base independence, actual K/K' nesting for all other donor bin labels, true per-column Rado rank and tied control intersection, and integer CRT/parity. Source locks above preserved. No arbitrary simultaneous column maps, no special geometric genericity asserted without an open witness, no numerical rank experiment.
