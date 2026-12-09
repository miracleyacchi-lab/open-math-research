# Unconditional local two-axis event-band theorem (2026-12-09)
Status: proved elementary necessary condition, not original H2 closure. All original H2 assumptions retained; theorem in fact holds on the larger exact-balance class. No bound on counts, transfer, degree or depth is assumed. This combines the previous exceptional-edge-order-events and frontier-rank-gap proofs, with separate event cutoffs and no global exceptional count. Novelty relative to the entire archive or literature is not asserted.

## Setup
Let a,e >=1, P finite distinct primes outside {2,5}, satisfying
(2^a+1)(5^e+1) prod(p+1) = 2^(a+1)5^e prod p. (E)
Every ordinary prime q has exactly one supplier, by its valuation in E. The ordinary edges p->q (q|p+1) strictly decrease since p+1>=2q. Thus the forest has disjoint source forests D2,D5. Write F(A)=prod_{p in A}(1+1/p).
Delete the downward edges of every nonleaf p not having exactly one ordinary child q with p+1=2q. The remaining components are unit paths, ascending s,2s-1,...,r. Call a path simple if its bottom is an original leaf and its top a true source root; otherwise special. Let S be the set of special bottom labels, and D the set of pairs (beta,d) for simple paths, where beta=2 or 5 is its source and 2d=ord_r(beta). Then r|beta^d+1, r>=2d+1, and d|N with N/d odd, N=a or e as appropriate.
Put U(s)=s*2^s. Every unit path starting at prime s has r<U(s): its kth label is 1+2^k(s-1); reaching k=ord_s(2)<=s-1 would produce a larger multiple of s.

## Theorem
For arbitrary integers s0,d0>=3, put
V=max(U(s0),5^d0+1), t=ceil(log_2 V),
L(t)=1+ceil(t/2)(ceil(t/2)+1)/2,
z0=2tL(t), g(z)=z+2ceil(log_2(z+16))+6, m=g(z0),
M=2^m, C=floor((U(M)-1)/2).
If max(2^a,5^e)>=M, then either S meets (s0,M], or D contains a pair (beta,d) with d0<d<=C. This is unconditional for every E, independent of the number of events outside those bands.

Proof. If neither event exists, a special path either starts at s<=s0 and ends below U(s0), or starts above M. A simple path of d<=d0 ends below or at 5^d0+1. For any other simple path, d>C implies r>=2d+1>U(M), hence its bottom exceeds M by the unit-return bound. Therefore every ordinary label is <=V or >M.

A=P intersect [3,V] is downward closed. Let H=sum_A v2(p+1), W=sum_A v5(p+1), R=product of its forest roots. Cancelling each ordinary factor in the subtree exactly once yields F(A)=2^H5^W/R. Its roots have distinct original leaf descendants. Any original leaf p<=2^t satisfies p=2^h5^w-1, h>=1,w>=0,h+2w<=t (p odd), with h+w odd unless p=3 by reduction mod 3. Counting possible h for each w gives at most L(t) leaves and hence R<=2^(tL(t)).

For the tail of the ENTIRE original forest, choose one ordinary child per nonleaf and keep just these edges. This partitions it into paths each starting at a distinct original leaf, ascending p' >= 2p-1. Each path contributes at most one label to (2^j,2^(j+1)], and at most floor((j+2)^2/4) paths can start at or below 2^(j+1), by counting the pairs h+2w<=j+1. Therefore
sum_{p>2^u} 1/p <= sum_{j>=u}(j+2)^2/2^(j+2) = (u^2+6u+11)/2^(u+1).
No total path count enters this inequality.

Let b=min(2^a,5^e), Q=max(2^a,5^e), T_b=2b/(b+1). E gives F(P)=T_b/(1+1/Q)<2. The positive difference T_b-F(A) is at least 1/(4R^2). If b<4R, this follows from its integer numerator and denominator (b+1)R<=4R^2. Otherwise 2-F(A)>=1/R and 2-T_b<1/(2R). Thus the gap is >=2^(-z0-2).

Since Q>=M and all omitted labels exceed M,
T_b-F(A)<=2/Q+2 sum_{p>M}1/p <=(m^2+6m+13)2^(-m).
For l=ceil(log2(z+16)), the elementary inequality z+16<=2^(ceil(z/2)+4) implies 2l<=z+9; at m=g(z) this gives m+3<=2(z+16). Consequently 4(m^2+6m+13)<=20(z+16)^2<2^(m-z). The upper gap is strictly less than 2^(-z0-2), contradiction. QED.

Adaptive version: replace z0 by ceil(log2 R^2) and m by max(t+1,g(z0)), with R from the actual prefix. The same proof works because (m^2+6m+13)2^(-m) is decreasing for integer m>=0.

## One-source variant
Define X=v5(2^a+1)+sum_{D2} v5(p+1), Y=sum_{D5}v2(p+1). By E, Y=floor(log2(5^X)), X<=e. For source S=D_beta use (beta,gamma,N,Z,B)=(2,5,a,Y,X) or (5,2,e,X,Y+1). The exact source phase is
T=gamma^B/beta^Z=(1+beta^(-N)) F(S), 1<T<2.
The total own charge sum_{p in S}v_beta(p+1)=N-Z.
Use the same two event types restricted to S; V=max(U(s0),beta^d0+1), t=ceil(log2 V), A=S intersect [3,V], H=sum_A v_beta(p+1), W=sum_A v_gamma(p+1). Let z=ceil(log2(beta^(Z+H))), m=max(t+1,g(z)), M=2^m, C=floor((U(M)-1)/2). Then either
(i) N-Z-H<=1 for beta=2, or N-Z-H=0 for beta=5;
(ii) a source special bottom is in (s0,M], or a source simple half-order in (d0,C].
Indeed F(A)=beta^H gamma^W/R, and
T-F(A)=gamma^W (gamma^(B-W)R-beta^(Z+H))/(beta^Z R)>=F(A)beta^(-Z-H)>=beta^(-Z-H)
using the positive integer in parentheses (B>=W). Outside case (i),
T-F(S)<2 beta^(-N)<= (1/2) beta^(-Z-H).
Hence F(S)-F(A)>(1/2)beta^(-Z-H). Absence of (ii) implies all omitted source labels exceed M, so F(S)-F(A)<=(m^2+6m+11)2^(-m)<2^(-z-2)<(1/2)beta^(-Z-H), contradiction.

## Divergent sequence consequences
Any hypothetical a_j->infinity sequence admits a diagonal subsequence on membership of the countable event coordinates S,D. For every fixed s0,d0>=3, its limiting event sets must hit at least one of the two finite bands of the theorem. This follows by eventual membership agreement on the finite bands and Q_j->infinity. Thus at least one limiting set is infinite. If D_infty is finite, take d0 above every limiting half-order. Then S_infty has an element in (s0,M] for every s0>=3. In particular a divergent family cannot have both types escaping every fixed finite window. For bounded e, the earlier zero-charge-quotient-rigidity Section 8 gives Omega(a_odd)<=2X+1 (with X<=e). The order count |D|<=tau(a_odd)+tau(e_odd) is then uniformly bounded; hence D_infty is finite, and infinitely many recurring special bottom labels are necessary. This last fixed-e corollary uses the previous Section 8 result, not a new independent proof of it. It does not establish that the special labels cannot exist. For unbounded X the proof allows unbounded occupied source orders and special bottom labels. Neither residual regime is closed.

## Audit
Read current ledger snapshot blob faf1e9864e59466784006df1c293483e29a39446 (5402 lines); current main all-length-fibonacci proof blob 03e73c0422df346113f2672cd355515b341d16c1, exceptional-edge-order-events proof 5640246c70a86779852003c50cccee41618d08e4, derived-source-events proof 8be73a5ac59fdf2dbdeb1b85cb6e23a00527250e, frontier-rank-gap-20261208 and zero-charge-quotient-rigidity Section 8 (blob 1688297e2e37cb7c242ff30cb8b10e3c79ff975f). Original H2 archived definition blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Official PR 169273 is merged but proves a reduction, not original H2. No claim of exhaustive archive or literature re-verification.
Independent finite integer/rational test script run twice, cmp identical:
threshold=2001 parity=99 shell=100 rational=93264 admissible_forests=9 event_geometry=296 exact_E=3 source_prefix=20 PASS
The three E examples have (a,e)=(2,1),(6,1),(18,4), outside H2. Other admissible closures need not satisfy E. Finite tests are checks, not the proof. Lean and Lake unavailable locally. Any accompanying Lean helper is uncompiled, not official verification. No submission or old-fork modification. Absolute a bound remains open.
