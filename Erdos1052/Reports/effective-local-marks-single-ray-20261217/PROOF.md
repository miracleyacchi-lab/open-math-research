# Effective local marks and single-ray rank-one obstruction (M), 2026-12-17 JST

Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2 children; also arbitrary unitary perfect numbers with bounded moving repeated odd support. No official solution.

## Uniform reciprocal tail
Write n=2^a prod_{q in S} q^{E_q} prod_{p in P}p, E_q>=2, |S|<=r, P the ordinary odd primes of exponent one. The distinct odd component labels Z are P together with q^{E_q}. Then F=prod_{z in Z}(1+1/z)=2/(1+2^{-a})<2. Odd n is impossible: v2 of prod(p^e+1)=2n forces one component, which cannot be perfect; n=1 also fails. Thus a>=1.

Every ordinary prime receives exactly one occurrence from a source or a larger ordinary prime. Its children are the factors of p+1 outside {2} union S, each of multiplicity one. This gives a finite descending forest. Select one child per internal vertex to partition the forest into upward paths from leaves. Along a path y>=2z-1, so the reciprocal sum starting at z is <=2/(z-1). Leaf l+1 belongs to D={2^h prod q^{w_q}: h>=1,w_q>=0}. By geometric series sum_{d in D} d^{-1/2}=(sqrt(2)-1)^{-1} prod_{q in S}(1-q^{-1/2})^{-1}<C=3^{r+1} (each factor is <3).

For integer H>=3 the number of leaves <=H is at most C sqrt(H+1). Each corresponding path contributes at most 2/H above H. Each path starting at l>H contributes at most 2/(l-1)<=4/(l+1), and their total is <=4C/sqrt(H+1) by the series bound. Repeated components above H contribute at most r/H. Since 2sqrt(1+1/H)<=3 and r<=C, the full odd-component reciprocal tail is <=D_r/sqrt(H), D_r=8C. No leaf, exponent, depth, charge or base-size bound is assumed.

For arbitrary finite S, if W=sum_{q in S}q^{-1/2}<=B, the same geometric product is <=3 exp(3B) by -log(1-x)<=x/(1-x) and x<=1/sqrt(3)<2/3. Repeated tail <=H^{-1/2} sum q^{-E_q/2}<=B/sqrt(H). Thus the full tail <=(21 exp(3B)+B)/sqrt(H), without a cardinality bound. On any hypothetical sequence with least odd component tending to infinity, W must tend to infinity: a bounded-W subsequence would give F tending to 1, contrary to F>=4/3.

## Effective marked intervals
Mark every ordinary leaf, branching ordinary vertex, internal ordinary vertex with smooth multiplier M(p)=2^{v2(p+1)} prod_{q in S}q^{v_q(p+1)} !=2, and each repeated component label q^{E_q}. Branches with M(p)=2 are marked separately and are not counted as exceptions. For S={5} the exception definition is the exact registered R2.H2 definition.

For integer M>=3 let U(M)=1+2^{M-1}(M-1), H(M)=(8D_r U(M)^{U(M)})^2. If 2^a>=8U^U, there is a mark in (M,H]. Otherwise every ordinary p in that interval has one child (p+1)/2 and no other multiplier. Descend to some prime z<=M. The reversed path is p_j=1+2^j(z-1). At j=ord_z(2)<=z-1 it is a proper multiple of z, so any prime path is shorter and p<=U. Thus no ordinary component lies in (U,H]; neither does any repeated component since it is a mark.

F0=prod_{z in Z,z<=U}(1+1/z)<2 has denominator <=U^U; hence 2-F0>=U^{-U}. But 1-prod(1+1/z)^{-1}<=sum 1/z, so
2-F0=(2-F)+(F-F0)<=2/2^a+2 sum_{z>H}1/z <= (1/2)U^{-U}, contradiction.

Iterate M_0=3, M_{i+1}=H(M_i); for k>=1 set A_k=3+U(M_{k-1}) ceil(log_2 U(M_{k-1})). If a>=A_k, at least k distinct marks occur <=M_k. At most L ordinary branching vertices exist in a forest with L leaves (edge count). If L<=L0, at least max(0,k-2L0-r) actual internal exceptions occur <=M_k. Taking k=2L0+r+K0+1 gives a<A_k if there are at most K0 exceptions below M_k. Thus bounded-leaf sequences with a->infinity must have arbitrarily many exceptions at fixed cutoffs eventually, not only exceptions moving to infinity. The cutoff-gap architecture and conditional boundedness are already in merged PR #169273; the differences here are a leaf-independent tail, moving repeated supports, and localization. Neither child is proved.

## Compactness and the one-ray obstruction
Given a sequence with a->infinity and |S|<=r, diagonalize fixed odd-component membership and fixed repeated-base membership. At most r repeated components survive. Finite-cutoff abundance products stabilize; their difference from full abundance is at most 2D_r/sqrt(H). The limiting product is exactly 2. Ordinary support must be infinite: a finite product of odd-component ratios cannot equal 2, by v2 (exactly one component would be necessary and its ratio is <2).

Fixed ordinary vertices retain their complete child sets and at most one ordinary parent. If L<=L0, the limiting forest has at most L0 leaves. Every vertex descends to one, so it is a union of finitely many upward paths, at least one infinite. At most L0-1 branching vertices occur in a nonempty forest: take any finite collection of branching vertices, its finite downward closure, and count edges. Each infinite ray is eventually unary.

Suppose precisely one infinite ray exists up to a common tail. All vertices outside a chosen tail are finite in number, so that tail's abundance is rational (total 2 divided by finitely many rational ordinary and repeated factors). If its unary multipliers are eventually powers of one fixed integer b>=2, start there and write p_j=b^{h_j}p_{j-1}-1, h_j>=1, H_j=sum_{i=1}^j h_i. Telescoping gives
prod_{i=0}^j(1+1/p_i)=(p_0+1)b^{H_j}/p_j,
p_j/b^{H_j}=p_0-sum_{i=1}^j b^{-H_i}.
Rationality of the limiting abundance implies rationality of sum b^{-H_i}. Its base-b digits are the indicators of H_i, hence eventually periodic (including the eventually-all-ones alternative for dyadic rationals). There are infinitely many nonzero digits, so the successive positive gaps h_i are eventually periodic. Over a full period the recurrence is p -> b^B p-c for fixed integers B>=1,c>0. The starting ordinary prime does not divide b, since b divides a smooth unary multiplier. Modulo that prime this affine map is a permutation, so a positive iterate returns to zero; the later strictly larger vertex is composite, contradiction.

For S={5}, the sole ray cannot eventually have all multipliers powers of 2, or more generally all (v2(p+1),v5(p+1)) on any one rational ray through the origin. A bounded-leaf infinite-a sequence therefore has >=2 inequivalent infinite rays or a sole infinite ray with infinitely many five-supplying vertices and no eventual rank-one multiplier alphabet. For moving repeated bases, a sole ray needs infinitely many vertices supplying a stable repeated base; if all repeated bases tend to infinity then >=2 rays are necessary. Multiple rays can have a rational product without individual rationality, so the argument does not exclude them. One mixed ray with genuinely varying 2,5 ratios also remains possible by this proof. No absolute bound on a or X is established.

## Status
Elementary paper proof; no finite computation or external analytic theorem used for the universal claims. Both exponent parities are allowed. Exact R2 definitions from upstream blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6, official target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; merged reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 ; upper target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2 . Prior research main 1b608934013e168489cf6612cf3f37fbde9ff9e8, direct-three-rigidity-20261217. No official node closed, no Lean/kernel/checker validation. Full ledger/novelty/lease and exact resource allocation audits incomplete.
