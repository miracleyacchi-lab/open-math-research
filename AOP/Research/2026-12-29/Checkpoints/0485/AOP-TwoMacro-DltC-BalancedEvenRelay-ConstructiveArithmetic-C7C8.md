# Constructive balanced-even endpoint arithmetic for bidirectional migrated chains

This is a sufficient arithmetic theorem for genuine normalized integer-density seam upper repair when 0<D<C, followed by exact C=7,8 applications. It consumes the actual rank in AOP-TwoMacro-MigratedChain-LongRelay-ActualBoundaryProjection-ConditionalTheorem and the mandatory AOP-TwoMacro-MigratedChain-BidirectionalRelay-EndpointOrder-Addendum. No new independent geometric rank assumptions. Lower rank consumes the previously audited no-dummy signed lower window theorem individually. The arithmetic itself does NOT imply the gates hold for every normalized format.

## Setup and explicit sufficient conditions

Core is any actual Segre with at least two factors, ambient M, projective dimension C+1. P,Q≥C+1, P+Q=M, A=P−1,B=Q−1. λ=ceil(CPQ/M)−1, D=CPQ−λM, 0<D<C. Choose common nonnegative u+v=C−1, H=λ−uQ, L=λ−vP, with 0<H<Q and 0<L<P. These are exactly the normal private baseline counts and extra group counts for the physical long chain. In this range the choice u=floor(λ/Q), v=floor(λ/P) exists: λ/Q+λ/P=C−D/(PQ), and D<P,Q. Neither remainder can be zero (otherwise D divisible by Q or P from CPQ−λM), and if the floor sum were C−2, the two positive gaps to their ceilings would total at least 1/Q+1/P>D/(PQ), contradiction. Thus floor sum=C−1 and strict H,L.

Select per mixed low-row source j=1,…,A a number r_j of exclusive LL pair slots, and per mixed low-col source i=1,…,B a number s_i. Require 0≤r_j≤v, 0≤s_i≤u, 2r_j,2s_i≤C−1, and Σr_j+Σs_i=λ. These pair capacities may vary; in literal records only two adjacent values per side. Let h_R(j)=C−1−2r_j, h_C(i)=C−1−2s_i, R_R=2Σr_j, R_C=2Σs_i. These are true residual dimensions after assigned mixed high tests, and their sum 2λ exactly fills all LL target rows. Let c_A=min h_C,m_A=max h_C,c_B=min h_R,m_B=max h_R.

Define K_A=L+v−1−m_A, K_B=H+u−1−m_B (full extra groups after removing own low vertex, nested mixed groups and normal private baseline). Number of partial groups m_A−c_A,m_B−c_B. Actual scalar demands:
T_A=H A+K_A Q+Σ_{c_A<j≤m_A}(Q−#{i:h_C(i)≥j}),
T_B=L B+K_B P+Σ_{c_B<j≤m_B}(P−#{i:h_R(i)≥j}).
Every partial group has at least 2 allowed positions, because a nonbridge mixed source with min degree c_A or c_B is not assigned there, and bridge always remains. Set d_A=max(0,T_A−QA),d_B=max(0,T_B−BP). Require
 K_A≥d_A, K_B≥d_B,
 K_A+m_A−c_A≤A, K_B+m_B−c_B≤B,
 d_A<L, d_B<H.
Thus select deletions from full EXTRA groups only, each leaving at least 2 HH-allowed positions. Slabs after deletion are actual row-full (square when deletion positive).
Equivalent useful count simplification:
T_A−QA=R_C−λ+C−1−D−c_A,
T_B−BP=R_R−λ+C−1−D−c_B,
obtained by expanding partial counts and u+v=C−1. This explains how near-balanced R_R,R_C lowers total endpoint cross demand. It is only arithmetic, not itself a rank statement.

## Complete cyclic LL/private allocation (no collision assumption)

Use λ offset labels 0,…,λ−1 corresponding to cyclic differences of low-col and low-row chain labels. Put row-owned LL exclusive pairs in offsets 1,…,Σr_j consecutively by source; put 0 and remaining offsets on col-owned pairs consecutively. Need Σs_i>0, as in all literal records. Each offset receives exactly two LL rows from a single actual mixed source. Each source's assigned r_j or s_i pairs fit its private v or u baseline quota by the explicit inequalities. In particular no singleton compatibility is needed.

Construct row-side normal private lists of v offsets for A nonbridge high columns. First put their owned offsets into their own list; fill unused positions using as yet unassigned offsets other than 0. Construct a bridge private list of v remaining offsets, and a free list of L offsets including 0. Counts match since Av+v+L=λ; all normal private labels exclude 0, and the free list can include 0 because L>0. Construct col-side lists of u offsets for B nonbridge rows similarly, putting each owned offset except 0 into its own private list; the sole 0-owner uses the free list. The bridge uses u offsets, free H includes 0, since Bu+u+H=λ. Both partitions independent; each uses the same cyclic offsets but refers to different physical motion orientations. Reusing an offset in a free group for a bridge source and a mixed source is permitted: their distinct actual row/col motion vectors are free, not normal private restrictions. No mixed owner uses a bridge-private offset.

Now in ROW-side free L select d_A distinct labels other than 0 (possible by d_A<L), to be A FULL extra col groups with deleted bridge position. From row bridge-private ∪ row-free remaining labels other than 0/deleted choose m_A nested mixed high external col labels. This is possible since size v+L−1−d_A≥m_A by K_A≥d_A. The first c_A are wholly mixed at nonbridge rows, so their bridge positions plus own0 give precisely c_A+1 original cross specials. None are normal private labels; all normal private labels are external and assigned as endpoint A HH col baseline. Other remaining groups fully HH, including all deleted ones before deletion. Mirror with col-side H/u, d_B,m_B,c_B. The common normal labels in ALL internal chain blocks are these same normal/private assignments, with bridge lists reused as S/T. Consequently cross-source output into endpoint HH baseline rows identically zero, as required; original cross special directions and extra repair directions genuinely available. No baseline alignment guessed from capacities.

All mixed+LL rank hypotheses of the one-hole/migrated-chain proof now have concrete physical offsets: exclusive pairs use only own private or free groups; assigned mixed high tests are in opposite orientations and disjoint from normal HH baseline; special/extra repair variables occur at bridge rows/cols without a mixed source. Each partial HH column/row group has at least two allowed positions and each deletion occurs in a fully extra group. The actual geometric rank is precisely the audited theorem, not checked by counting alone.

## Relay allocation and exact threshold

Let left internal blocks be listed from center outward toward endpoint A, with d_j deleted outgoing EXTRA col targets and f_j freed incoming S baseline specials; right blocks from center outward toward B, with mirror quantities. Each list nonempty; start d=0 on both central blocks, and for successive outward blocks require d_{j+1}≤1+f_j. Left gate
0≤d_j≤L, 0≤f_j≤min(u,D−1+d_j,Q−H−1).
Right gate
0≤d_j≤H, 0≤f_j≤min(v,D−1+d_j,P−L−1).
Choose actual distinct global extra labels for deleted positions, and bridge-private labels for freed positions, for example initial segments of the respective lists; within each block these are distinct. Center edge no deletion, original cross specials at most C−1. Require outward final values f_A,f_B satisfy
 c_A+1+d_A+u−f_A≤C,
 c_B+1+d_B+v−f_B≤C.
Thus every physical cross owner has no more than C obligations. Direct/Schur cross rank and previous/internal solves apply in opposite directions until center. **Mandatory order** first solve endpoint HH baseline RHS with a fixed preimage, then mixed assigned/LL, then regular endpoint HH/cross repairs in the relay order. The cross baseline zero alignment above is essential. Interior maps row-full after deleted rows and genuine rank free-special repair, not inferred from arithmetic.

If the demanded frees do not exceed min(u,Q−H−1,D−1+L) on left and min(v,P−L−1,D−1+H) right, these finite lists can always be chosen: from center d=0 set f=min(capacity,D−1+d), then outward d=min(maxDelete,1+f) and again f=min(capacity,D−1+d); when below the desired attainable cap f increases by at least D>0 until saturation. (Only use this arithmetic recurrence under exact caps.) Insert center-adjacent d=f=0 blocks if more total capacity needed; they do not violate neighboring inequalities because initial old center d=0. With k=2+#left+#right, choose kD>C. For t≥kλ, actual λ chains each of k blocks fit, and g(t)=CPQ t/(Mt+C) satisfies λ<g(t)<λ+1 because Dt>Cλ. Upper actual critical r=PQt−λ established by chain and complete packets. Lower actual r=PQt−(λ+1) separately by audited one-hole lower signed window with λ'=λ+1,D_{λ'}=D−M, X'=(λ'−1)(A+B)−CAB, choose 0≤h_R,h_C≤min(C−1,λ'−1) satisfying X'+D_{λ'}−C≤h_R A+h_C B≤X'. The proof of the lower signed theorem for this single sign does not use D≥C once true critical rounding already holds. Complete packets in lower sign are column-injective since D_{λ'}<0. Both signs ⇒ all secants by actual subset/superset argument.

## Literal C7/C8 applications and exact checker

Files:
 /agent_notes/AOP-C7-C8-DltC-BidirectionalRelay-BalancedPairs-LiteralArithmetic.json
 /agent_notes/AOP-C7-C8-DltC-BidirectionalRelay-BalancedPairs-ExactArithmeticChecker.js
 /agent_notes/AOP-C7-C8-DltC-BidirectionalRelay-BalancedPairs-ArithmeticLog.json
Checker enumerates all actual core dimension products via partitions of C+1 into ≥2 positive integers, P from C+1 through floor(M/2), Q=M−P, D<C. It checks exact partition of cases, and for every accepted literal record checks baseline counts, capacity, exact slab demands/deletions, relay recurrences/edge counts, actual private/free offset construction, lower window, true rounding and threshold. No tangent rank search. Exact result 35 pairs, 26 certified, 9 uncovered, specifically C7 20/24 and C8 6/11. The previous M64,P29,Q35 D1 example is among these (different valid even-profile arithmetic with mirrored relay lengths), so 25 additional families. All t≥literal tmin=λ k. This is an infinite theorem for each certified pair and any actual core of its fixed projective dimension and ambient product.

Uncovered in THIS sufficient criterion: C7 (M,P)=(45,8),(64,10),(108,13),(256,29); C8 (50,9),(54,11),(108,11),(108,16),(162,11). This is NOT nonexistence of other actual allocations or defectivity. For highly skew ratios the first obstruction in this model is actual total mixed capacity on the shorter side: R_R≤(C−1)(P−1) may force |R_R−λ|>D even if all relays saturated, so the endpoint cross counts cannot fit. Additional source geometry/more than one simultaneous migrated deficit per endpoint, or a different actual LL-target assignment, would be needed; no universal D<C conclusion here. This sufficient theorem and finite arithmetic applications are independent of any D≥C arithmetic diagnostic for these C values.
