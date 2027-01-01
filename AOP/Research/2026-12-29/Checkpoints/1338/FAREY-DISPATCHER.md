# Direct prescribed near-balanced threefactor critical ranks: uniform small mixed packets and Farey decomposition

2027-01-01. Mathematical candidate consuming actual variable-column multibin packet theorem SHA7602331d70451342b6e617a83cc4f208585f8c08d25ef7b1358d08ec3b45715a (/agent_notes/AOP-ThreeFactor-SharedMultiBin-VariableColumnRooms-AllRationalProfiles-20270101.md), subject to independent acceptance. It is a finite test on ANY actual prescribed three-factor format and its true adjacent ranks under the explicit below size/margin gates, not a rational-ray extrapolation. Old same-sign Farey slab proofs remain unchanged: their child is one width-b marked tensor with high owner counts. Here a Farey packet consists of multiple interacting true binary donors/receivers, closed by the actual mixed Schur map, not by any asserted large-width child rank. No numerical tensor computation, no H3 changes.

## 1. Uniform actual small-packet criterion

Let sorted actual vector dimensions satisfy A≤B≤C≤2A, C even, A≥1024. At one literal critical R=floor(ABC/(A+B+C-2)) or ceil, put n=C/2, L=A+B-2,H=AB-R, t=floor(R/n)+1, n_D=R-n(t-1), n_Q=n-n_D. In genuine mixed regime define kappa=tL-2H>0, delta=2H-(t-1)L>0, kappa+delta=L. Require **both mixed rooms at least A/4**. These are actual literal parameters; in nonmixed regime use prior binary same-sign oracle.

For ANY packet P≥1 donor blocks and Q≥1 receiver blocks with P+Q≤A/256 and available in the actual roster (each packet retains its own real labels), define tau=t mod2, and choose g=16Q or 16Q+1, whichever has parity delta when t even, or parity kappa when t odd. Lower packet succeeds if its actual signed room W=Qdelta-Pkappa≥0, upper succeeds if W≤0, subject only to the following parity correction:
- when t even and Q odd, or t odd and P odd, require W≥g for lower or -W≥g for upper;
- otherwise no extra margin.
All actual geometric and exterior-label capacities of the variable multibin theorem then hold automatically. In particular if P,Q both EVEN, sign compatibility alone suffices for any such actual small packet. This works for arbitrary integer aspect/fraction inside the bounds, with no fixed denominator assumed, no rank sweeps.

### Exact proof of uniform scalar bounds

Let R*=ABC/(L+C). At the two literal criticals |R-R*|<1 unless perfect (then equal). For the ideal binary population 2R*/C=2AB/(L+C), monotonicity in B with C≤2A gives
  2AB/(L+C)≥2A²/(4A-2)>A/2+1/4.
With C≥B and B≤2A, maximum is bounded by 4A²/(5A-2)≤0.805 A for A≥128. Therefore A/2≤t≤0.82 A for A≥1024, using population rounding error≤2/C≤2/A and t within (0,1] above 2R/C (the case t=floor(x)+1 at integer correctly gives +1). Also R≥A²/5-1 since L+C≤5A, and R≤0.503 AB+1 since C/(L+C)≤2A/(4A-2). The true radial count R≤AB, as R*<AB. L≤3A.

Write k=P+Q≤A/256. Then Q≥1, g≤16Q+1≤17Q and also g≤A/16+1. Since delta,kappa≥A/4 and A≥1024, delta≥g, delta≥2g, kappa≥g. If t even, delta parity given and (by definition) kappa even, so choose g of delta parity to express delta as sum of g positive odd delta_r. If t odd, delta even and g of kappa parity, split delta into g positive even delta_r. Take balanced integer rooms differing by at most2. Put h_r=(t-1+delta_r)/2. Then
  delta/g-2 ≤ delta_r ≤ delta/g+2 ≤3A/(16Q)+2.
Choose lower M_r as largest integer ≤Qdelta_r of parity tau P, upper as smallest integer ≥Qdelta_r of that parity, valid with baseline tau P as checked next. Thus M_r lies between Qdelta_r-1 and Qdelta_r+1. In either sign,
 Qdelta_r-1 ≥ Qdelta/g-2Q-1 ≥ A/68-2A/256-1 ≥ P
because P≤A/256 and A(1/68-3/256)>1 at A≥1024. This proves sufficient baseline even if t odd, all donors must use at least one actual mode in each column.

Since g chosen with parity kappa for odd t, actual donor capacity kappa itself has desired parity tau g and kappa≥tau g. In lower allocator Σ M_r=Qdelta if compatible parity, otherwise Qdelta-g; upper Σ M_r=Qdelta if compatible parity, otherwise Qdelta+g. Hence the stated sign/extra margin exactly ensures transport of all donor modes or all target cokers using previous §5. No second hidden parity loss. The upper rounding formula remains valid because Qdelta_r≥tau P. For even t, Q odd gives odd Qdelta_r; for odd t, all Qdelta_r even but tau P odd iff P odd. This accounts all cases.

Check CAP exactly. M_r≤3A/16+2Q+1≤25A/128+1. Consequently:
  M_r(1+1/Q)+2 ≤25A/64+4 < A/2 ≤t.
  M_r(1+1/(2Q))+P ≤19A/64+3/2.
  M_r/(2Q)+P ≤13A/128+1/2 < A/4 ≤h_r.
Moreover h_r≤(0.82A-1+3A/16+2)/2=403A/800+1/2, so A-h_r≥397A/800-1/2 >19A/64+3/2. Thus every CAP inequality actual and h_r≤A. The original bin quota allocator uses disjoint literal owner subsets within each donor-column, no fictitious labels. A≥t and B-g-t≥A-A/16-1-0.82A=(47/400)A-1>0.

Exterior and vertical capacities: T=P t+Q(t-1)≤(A/256)(0.82 A), F=Σ(A-h_r)≤gA≤A²/16+A, Emax=floor((delta-g+kappa)/2)≤L/2≤1.5A. Hence
 R-T-F-Emax ≥(1719/12800)A²-(5/2)A-1>0
for A≥1024. Also A(B-g)≥AB-A²/16-A≥15AB/16-A>0.503AB+1≥R≥R-F. All exterior labels genuinely from other blocks, automatically many enough; these inequalities still hold when P,Q and g vary with A inside the stated cap. Thus G1v/G2v and all actual vertical rank and shared Rado transfer conditions verified, not merely arithmetic necessity. This proves the uniform criterion.

## 2. Exact literal Farey packet dispatcher

Same physical setting and true sign R, genuine mixed interior rooms. Let K=floor(A/512)≥2 and rho=n_D/n∈(0,1). Find its exact reduced Farey bracket of order K. If rho itself has reduced denominator≤K, use that one fraction. Otherwise choose adjacent a1/b1<rho<a2/b2 with b_i≤K and a2 b1-a1 b2=1 (ordinary Farey sequence consecutive-fractions property), yielding exact nonnegative integers
 lambda1=a2 n-b2 n_D, lambda2=b1 n_D-a1 n.
Then (n,n_D)=lambda1(b1,a1)+lambda2(b2,a2), i.e. literal subdivision of the roster into lambda_i packets of a_i actual donor blocks and b_i-a_i actual receiver blocks. For equality ratio, n is an integer multiple of its reduced denominator, use that many equal packets. No rounding or unverified width partition.

For EACH used fraction a_i/b_i require
 a_i/b_i ≤ delta/L for lower, or a_i/b_i ≥ delta/L for upper.
Indeed its packet room W_i=(b_i-a_i)delta-a_i kappa=b_i delta-a_i L. Drop zero-use groups. At lower endpoint 0 corresponds to underfull receiver blocks alone (independent CP0883); endpoint1 cannot be used since delta/L<1. At upper endpoint1 corresponds to overfull donor blocks alone (full CP0883); endpoint0 impossible since delta/L>0.

For each used interior type group the lambda_i copies into pairs of identical packets; each DOUBLE packet has P=2a_i,Q=2(b_i-a_i) even, total ≤2K≤A/256, and same correct sign. By §1 actual all required ranks, no parity loss, using genuine disjoint packets with actual exterior labels (all outside the packet). If lambda_i odd one SINGLE packet remains. It also satisfies total bound; check only its exact parity branch and, if necessary, extra signed room ≥g=16Q or +1 chosen as in §1. At most TWO single-packet checks, each no tensor search. If all pass, the whole ordinary affine tangent rank at this literal R is the expected lower or upper by previous physical global direct-sum proof. Both true adjacent critical ranks may use different axes/brackets; their success supplies all ordinary ranks. A failed bracket or parity check is a proof-route residual, not mathematical defect.

This is a meaningful extension beyond fixed rational families: every actual near-balanced prescribed format with large enough A and literal room guards can be tested by its own Farey bracket, even if its ideal density has huge denominator, neither its true rank nor its dimensions lie on an explicit polynomial ray. For arbitrary aspect or smaller A the previous exact multibin packet gates remain available without these conservative numerical constants.

## 3. Exact remaining arithmetic localization

For the bracket not to sit on the appropriate side of the literal boundary delta/L, when rho is not already an exact included fraction, the true signed slope gap must fit STRICTLY inside its containing Farey interval. Indeed
 |rho-delta/L| = |ABC-R(L+C)|/(nL)
by n delta-n_D L=ABC-R(L+C). Let W_global=|ABC-R(L+C)|. If lower neighbor/upper neighbor required by §2 is beyond the appropriate boundary, the gap is <1/(b1 b2). For W_global>0 this implies
 b1 b2 < nL/W_global.
Farey adjacency gives b1+b2>K, hence min(b1,b2)<2 nL/(K W_global)≤6144 A/W_global:
 n=C/2≤A, L≤3A, K=floor(A/512)≥A/1024 for A≥1024.
Thus if the true absolute global room is at least c A for any fixed c>0 and bracket side fails, one of the two adjacent fractions has denominator <6144/c. This identifies a bounded-denominator neighbor, not an assertion of defect. Its distance from rho is ≤1/(b1 b2); the other denominator is typically large but the exact inequality is what is used. If W_global small or perfect this localization may not help. If rho is included exactly the correct sign automatically (since its own packet room has global sign), but singleton parity and room checks remain.

This proves a new exact actual finite dispatcher and residual reduction, not an all-formats conclusion. It explicitly excludes odd split width, small/tiny mixed rooms, failed parity remnants, and near-critical rational cells crossing the Farey boundary. These require further actual geometry, perhaps true overlapping packet repair instead of arithmetic. No statement that every possible near-balanced format satisfies the bracket. Independent math review requested.
