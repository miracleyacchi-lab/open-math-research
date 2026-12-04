# GCD-free bounded-donor interval transfer for nonperfect and perfect formats

2026-12-04 JST. Target: Arxiv.0805.3777.isGenericRank_of_le_critical. M (mathematical sufficient theorem, using prior split-second-order theorem) + C (executed integer and modular row audit), Lean P, original conjecture O. Start ledger a1c30869954dbba717f8cb4805f8564735a09516; source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read RESEARCH_WORKFLOW, VERIFICATION, previous split-second-order-triangular-parity PROOF.md blob dd268d132512aa1c1012f0e5b717b3782d20c95e, and the prior pencil-seed-rank PROOF.md blob 91b1c10c12aea3769eaf8227f7448ac3e47615b2. Reviewed concurrent projected-common-row ledger. No claim of exhaustive literature priority.

## 1. Scope correction: largest-axis coprime perfect case already solved

If a is the largest axis, r(a+b+c-2)=abc, and gcd(a,r)=1, then a divides S=b+c-2, while 0<S<2a. Hence a=S and r=bc/2. At least one of b,c is even. The December 3 pencil-seed-rank proof (commit 0c0c2592c43807e0c3faa56ee90444d8776816e9) establishes full span by splitting that even axis into width-two blocks with the other smaller-axis dimension many marks in each block. This is an existing result, not a new family or a new coverage gain. The nonperfect case is not implied. The prior December 4 grouped theorem requires M=gcd(a,r)>=2 (or an orientation satisfying that requirement); the present construction eliminates that requirement in an explicit parameter range.

## 2. Two-palette splitting lemma

Given distinct token weights 1,...,d, a transfer total B, and any decomposition B=x+y into nonnegative integers, it is possible to select disjoint subsets of weights with sums x,y if either:
(i) B=3 and d>=3, or 5<=B<=d; or
(ii) some integer L>=2 satisfies 2L+2<=d and 2L+2<=B<=L(L+1).

For (i), if both positive and unequal, select the two weights themselves. If equal then each is at least 3, so represent one as 1+(x-1), leaving the other weight x unused. Zero parts require only weight B. For (ii), interchange x,y to arrange x<=y. The weights 1,...,L have every subset sum from 0 to L(L+1)/2, and x is in that interval. Use the disjoint interval [L+1,2L+2] for y. Sums of q distinct integers in that interval are every integer in [q(L+1)+q(q-1)/2, q(2L+2)-q(q-1)/2]. This follows by starting at the smallest q and increasing from right to left up to their respective largest possible entries. For 1<=q<=L the upper end of the q interval plus one is at least the lower end for q+1, since q(L+1)-L-q^2=(q-1)(L-q)>=0. Thus their union for q=1,...,L+1 contains [L+1,L(L+1)]. By 2L+2<=B and x<=y, y is in that interval. This proves the lemma, including unsplit donors. The general multi-part case is not claimed.

## 3. Arithmetic sufficient theorem with no gcd hypothesis

Consider arbitrary positive integer axes (a,b,c), a number of terms r=ad+Q, d>=3, 0<Q<a, P=a-Q, min(P,Q)>=2, Q>=P. Define
 S=b+c-2,
 A=bc-r-dS,
 U=ceil(A/2), V=floor((S-A)/2).
Assume 0<A<S and PU<=QV. Put
 B0=floor(PU/Q), B1=ceil(PU/Q), D=floor(U/B0)+2,
 t=b-2d-1, E=ceil(Q/t).
Require B0>=1, t>=1, and either every integer B in [B0,B1] satisfies case (i) of Section 2, or a common L>=2 satisfies 2L+2<=d, 2L+2<=B0, B1<=L(L+1). Finally require
 c>=E+(D+2)(d+1).                                      (1)

Then the differential of the r-term rank-one sum map on C^a tensor C^b tensor C^c has full row rank at some actual point. Therefore the generic rank is <=r; if r is the expected ceiling then equality holds by the dimension-count lower bound. No divisibility of r by an axis or gcd(a,Q)>1 is assumed.

Proof:
(a) The directed quota of a small receiver is X=d(d-1)+A, of a large receiver Y=d(d+1)+A-S (previous split-second-order row budget formula, Section 2 (3), with no overflow). Baseline: arrange P small rows and Q large rows in their own cycles. Every source initially sends all its weights 1,...,d_h-1 to the next row of its own degree class. The cycles have no fixed points. Small rows need at most U additional token weight each. Large receivers can relinquish at least V weight from their baseline while satisfying Y. Since total PU<=QV, choose B_i in {B0,B1} for the Q large source rows with sum PU. Each B_i<=V and B_i<=U (Q>=P).
(b) Partition [0,PU) into P consecutive receiver intervals of length U. Partition the same interval into Q consecutive donor intervals of lengths B_i. A donor interval meets at most two receiver intervals with positive overlap because its length is at most U. Every positive overlap is an integer. Apply Section 2 to select disjoint token subsets from the list 1,...,d of that large source for the one or two overlap sizes. Redirect those tokens to the corresponding small rows. Each small receiver gains U weight; each large receiver loses B_i weight from its own baseline source. All actual directed quotas are satisfied (small receives d(d-1)+2U>=X, large receives d(d+1)-2B_i>=Y). No source is ever sent to itself. A receiver interval meets at most floor(U/B0)+2 donor intervals: after removing the first and last intersecting intervals, every interior interval has length at least B0. This bounds the number of incoming large sources per small receiver by D. Large receivers have only their baseline donor.
(c) Choose all small rows to have the same d-column support. Each large row uses this common core plus one of t extra columns, assigned cyclically with multiplicities floor/ceil(Q/t). The remaining b-d-t=d+1 columns are entirely unmarked. The core is never a hole; at all holes the column degree is <=E. A small receiver has at most one small donor and D large donors, and a large receiver has at most one large donor. Thus own plus all incoming donor labels are at most (D+2)(d+1). The number of distinct base and routed evaluations at any hole is at most E+(D+2)(d+1). By (1) there is no overflow, and the own/donor common labels are generically independent.
(d) Invoke the actual split-second-order theorem, prior blob dd268d132512aa1c1012f0e5b717b3782d20c95e: x_hi=e_h+eps*tau^k e_receiver, y_hi=f_i+eps V_hi; the tau limit first recovers all routed pair equations and the eps difference quotient recovers the equations at overlapping marked cells. Hence arbitrary support overlap and arbitrary split lists are legitimate, not independent artificial equations. For each receiver let B_j be its residual hole capacities, R the rectangle rank, W the number of non-donor column-star equations. Each donor label ell=(h,i) occurs in at most d_h<=d+1 distinct direction groups (at the different marked columns of its original source, including its star diagonal). In the exact partial rectangle maxflow, send all m_ell units of ell through distinct entirely unmarked columns. All donor coordinates are allowed at such columns, and their capacity c-d_p is at least the entire number of donor labels. Consequently every donor-label demand is met: R=sum m_ell, with no loss of rectangle rank. The remaining non-donor star vectors are independently free conditional on common labels and private hole constraints; the prior theorem yields exact limiting row rank min(sum B_j,R+W). Since every directed quota is met and there is no overflow, the exact row budget proves full rank of each row. The nonzero minors are in the same original common factor parameters; their product gives one simultaneous realization. The two successive nonzero minor lifts give full rank of the true differential for nonzero eps,tau. This proves the theorem.
The slack Delta=r(a+S)-abc equals QS-aA, and PU<=QV is exactly Delta>=P*(A mod 2)+Q*((S-A) mod 2). Thus slack can absorb odd quotas without using mixed tokens. Perfect formats in this construction need even quotas.

## 4. An infinite nonperfect family coprime to all axes

For every integer n>=1 define
 a=918n+7, b=108n+1, c=918n+12,
 d=51n, Q=612n+5, P=306n+2,
 r=ad+Q=46818n^2+969n+5.
Then b<=a<c<=(b-1)(a-1) and the expected ceiling is exactly r, because
 a+b+c-2=1944n+18,
 Delta=648n+6=(a+b+c-2)/3.
In particular no format is perfect. Direct substitution gives S=1026n+11, A=684n+7, U=342n+4, V=171n+2. Since Q=2P+1 and U=2V, PU<=QV. B0=V-1=171n+1, B1=V, D=4. Take L the least positive integer with L(L+1)>=171n+2. Then 2<=L<=13n, so 2L+2<=51n=d and 2L+2<=B0. The petal count t=6n and E=103. Thus c=918n+12>=103+6(51n+1), establishing every hypothesis of Section 3. We have
 grank_C(b,a,c)=46818n^2+969n+5
for all n>=1, without finite induction bases.
Coprimality: 3Q-2a=1 proves gcd(r,a)=1. Reduction modulo b gives 108^2 r=486 mod b, and b is coprime to 2 and 3, hence gcd(r,b)=1. Also r=c*51n+357n+5 and 357c-918(357n+5)=-306. Thus gcd(c,r) divides 306=2*3^2*17. Since r=2 mod 3 and r=5 mod 17, and r is odd exactly when n is even, gcd(c,r)=1 for even n and 2 for odd n. For every even n all three axes are coprime to r. In particular the earlier grouped theorem's multiplicity requirement fails in EVERY orientation. This is an independent geometric sufficient method in this parameter range, not a claim that earlier unrelated methods or the literature cannot prove these formats.

## 5. Audit and limitations

Executed verify.py (NumPy exact int64 modular elimination): 10,000 family arithmetic checks including 5,000 all-axis coprime. Exhaustive two-part splitting checks for d=3..30 and all qualifying B and 0<=x<=floor(B/2): 66,238. Scan sorted critical triples (3<=short<=40, short<=middle<=80, middle<=long<=160, long<=(short-1)(middle-1), excluding (3,odd,odd) square exception), expected r by integer arithmetic: 233,318 formats, 958 satisfy this theorem in at least one orientation (965 orientations), 292 all-axis coprime, 557 largest-axis coprime, 21 perfect. Of those 958, 950 do not meet even the prior grouped theorem's dimensional/gcd prerequisite in ANY orientation. This compares specific sufficient criteria only; NOT a count of new solutions relative to all prior research.
Explicit actual token plans for (a,b,c;r)=(64,24,68;679) and (98,22,78;858) check every base label set, every directed quota, no self-routing, independent common-label budgets, and blank-column flow capacities in all 162 rows. Selected a maximum-donor small row and one large row per format; GF1009 and GF1013, all eight projected actual limiting matrices achieve their predicted rectangle rank and full residual rank, transpose also checked; no retries. At (64,24,68;679), rectangle ranks 179/78, residual ranks 768/707; at (98,22,78;858), rectangle ranks 163/50, residual ranks 899/832; both primes agree. The finite checks concern the selected second-order limiting rows, not dense full original Jacobians. The general theorem uses the prior exact geometry and common-minor argument rather than extrapolating these tests.
An initial attempt to use a streaming execution session was unsupported; executed normally afterward. No local Lean/lake found. No new Lean formalization or official checker/PR. Remaining: Q<P requiring more than two parts per donor, insufficient slack for even rounding (mixed tokens), P or Q singleton, the explicit c-margin, narrower blank width, dependent common donor labels, unrestricted general geometry. Original conjecture remains open.
References: Friedland https://arxiv.org/abs/0805.3777 ; Abo-Ottaviani-Peterson https://arxiv.org/abs/math/0607191 ; https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; prior research blobs above.
