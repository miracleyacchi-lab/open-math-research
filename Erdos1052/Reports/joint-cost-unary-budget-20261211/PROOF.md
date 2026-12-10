# Hierarchical joint capacity and arbitrary unary-path aggregate budget (2026-12-11 JST)

M/C/O. Paper-level deductions with exact finite arithmetic regression; no open official node proved. Research start 5d485822db914d6b8d12c920308ed77a4595957d, ledger e30eeac98b92ea37921ec66565d8e61ed5ac765b, workflow c8eec8f1bd98c0589df86fc8a17728f7ad53be0e, verification fee1ace03945d460fdcefe86e70a28de4395f539, guard f804502402a6d60538e655d44072a3077f239f81. Previous reservoir-distortion-joint-capacity-20261211 proof blob a1f4178dc545f13b8ae1fb29d1cf888107515a02; root-leaf-distortion-first-power-20261211 c3c19c2113c1050106d57be34d995ada1b9ffda8; hybrid-capacity-packet-arms-20261211 a97a2de433c18505cfcbb8cde60d34da55fa4c8d. Also read split-dyadic-frontier, split-supply, valuation-lattice and targeted ledger comparisons. Previous official parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 / f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 and merged PR169273 are inherited provenance, not freshly re-fetched in this round. Public original problem and Formal Conjectures exact root definition read, still open. Assigned ID Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, .R2.H1/.R2.H2, sibling R3.H1 and original Erdős 1052; both e parities and literal premises preserved by working in broader exact balance. No full archive/competition/lease/official tree audit.

## A. Hierarchical hybrid joint capacity, all UPNs

Canonical components x=p^e have distinct bases and prod(x+1)=2 prod x. Binary component 2^a with a>=1. S is the set of odd split bases, receiving supply from >=2 distinct component numerators, hence each e_q>=2. Unsplit odd prime-power components form a forest, including unsplit repeated powers. Parent y and child x satisfy y-1>=2(x-1). A prime leaf s is a prime unsplit component with no unsplit child; s+1=2^h u v, h>=1, u odd squarefree containing exactly the odd prime factors of exponent1, v odd squarefull, (u,v)=1. Every odd factor is in S.

For nonempty I subset S write j=|I|, Q_I=prod_(q in I)q, w(I)=prod_(q in I)1/(q-1). Fix integers k,d>=1. Use previous joint capacity N_I[d]=#{prime leaves s: every q in I occurs to exponent exactly1 in s+1, s+1>=Q_I^d}. Exact balance gives N_I[d]<=min_(q in I)e_q. Also J subset I nonempty implies N_I[d]<=N_J[d]. For integer B0>=2 define
 C_(j,k,d)(n;B0)=sum_(I subset S, |I|=j, all q>B0) min(w(I),N_I[d]/Q_I^k).
Suppress B0=2 for full sum.

THEOREM A1 (new): uniform bound C_(j,k,d)(n;B0)<=C for SOME fixed j,k,d,B0 gives uniform reciprocal tails of all odd components. No bound on number of split bases, exponents, leaf count, clique size, or depth. General version: partition tuples (not bases) into G,H, such that sum_G N_I[d]/Q_I^k<=M and sum_H w(I)<=T, both uniformly bounded, on tuples all q>B0. The minimum-cost partition gives both bounds from C. For j=1 exactly the previous first-power far-scale criterion.

### A1a. Proof with explicit quantitative bounds

Inherit the previously proved weighted Selberg bound (hybrid-capacity-packet-arms-20261211 A1 and root-leaf-distortion-first-power-20261211 C): for each fixed K>=0 any even D>=2, sum_(m odd,omega(m)<=K,Dm-1 prime)1/m<=A_K W(D), W(D)=prod_(odd q|D)q/(q-1), with an effective tail E_K(Y)W(D) for m>=Y, E_K(Y)->0. These prior analytic inequalities were read, not fully independently rerun. Also absolute sum_(v odd squarefull)W(v)/v=prod_(odd q)(1+1/(q-1)^2)<3 and tail tends uniformly to0 (prior elementary Rankin estimate). Thus prime s with at most K odd first-power factors have uniformly vanishing reciprocal tails: write s+1=2^h v m, use weighted sieve with D=2^h v, sum over h,v, then use E_K on finitely many low h,v. No restriction on v.

Take B>=B0 integer, r=k+1. For each prime leaf s keep eligible factors q|u with q>B and q^(jd)<=s+1. At most B+jd-1 first-power factors removed: at most B low factors, and jd distinct factors with q^(jd)>s+1 would have product>s+1. Every j-subset of eligible factors qualifies for N_I[d]. A light matching means disjoint tuples in G. For all leaves admitting r disjoint light tuples choose one such matching. Since s+1>=2 prod_(i=1..r)Q_Ii, s-1>=prod Q_Ii, AM-GM gives 1/(s-1)<=(1/r)sum Q_Ii^-r. Summing chosen incidences, each at most N_I[d], bounds their total mass by
 M/(r B^j).                                                   (1)
This uses Q_I>B^j and r=k+1. For any other leaf, select a maximal matching of light tuples. It has <=r-1 tuples. Remove their <=j(r-1) vertices. Remaining eligible factors form a heavy clique (every j-subset in H), else matching not maximal.

Delete at most j-1 additional vertices to leave a subset C' of the clique of size j*l. Its vertices partition into l disjoint heavy tuples. Let D'=prod_(q in C')q. Remaining first-power factor m has at most
 K=B+jd-1+j(r-1)+j-1
prime factors. For leaves with omega(u)>=K+jJ, l>=J. Sum over possible D' of size jl partitionable into l disjoint heavy edges. Each D' corresponds to at least one unordered disjoint tuple partition; its weight W(D')/D'=prod w(I_i). Summing over all unordered l disjoint heavy tuples, dropping disjointness in ordered sums, gives
 sum W(D')/D' <= T^l/l!.                                     (2)
Overcount is harmless, no need to control actual clique cardinalities. Apply weighted sieve to s+1=2^h v D' m, with D=2^h v D' even, m odd and omega(m)<=K. Use 1/(s-1)<=2/(s+1), W(2^h v D')<=W(v)W(D'), sum 2^-h=1 and squarefull mass<3. Hence total mass of prime leaves with omega(u)>=K+jJ is <=
 M/(r B^j) + 6 A_K sum_(l>=J) T^l/l!.                        (3)
First choose B large, then J large, then a cutoff for leaves of bounded first-power complexity. All cutoffs effective from stated earlier sieve. Nonprime odd prime-power leaves have universal tail, since distinct bases and exponents>=2: sum_(x>b^2)1/x<=2/b by splitting bases at b, and 1/(x-1)<=2/x. Partition unsplit forest into disjoint leaf-started ascending paths by choosing one child at each nonleaf. At most H0 paths start at leaves<=H0; y-1>=2(x-1) gives, for M0=b^2>=H0>=3,
 sum_(all odd components x>M0)1/x <=2H0/(M0-1)+2 sum_(unsplit leaves s>H0)1/(s-1)+2/b.
Last term covers split components. Choose H0 then b to obtain theorem A1. No use of unproved prime-distribution conjecture, no assertion of uniform cost for all UPNs.

### A2. Multiplicative hierarchy across tuple orders

THEOREM A2: for fixed j,k,d,B0 and every integer l>=1,
 C_(lj,k,d)(n;B0) <= C_(j,k,d)(n;B0)^l/l!.                    (4)
Proof: partition each lj-subset I canonically into l disjoint j-blocks J_i (e.g. increasing consecutive groups). Let c(J)=min(w(J),N_J/Q_J^k). Claim c(I)<=prod c(J_i). If N_I=0 trivial. If all blocks choose weight, use w(I)=prod weights. Otherwise let L be nonempty subset of blocks choosing capacity. Each N_J>=N_I>=1, so prod_(J in L)N_J>=N_I. For other blocks w(J)>=Q_J^-k. Consequently prod c(J_i)>=N_I/Q_I^k>=c(I). The unordered block collection determines I, so summing over all unordered l-tuples and dropping disjointness bounds sum by the right side of (4). This proves a genuine hierarchy of sufficient criteria, not an assertion that bounded higher cost implies bounded lower cost. Abstract incidence model with arbitrarily many q, very many rows per q but no row sharing two different q, can have divergent C_1 and C_2=0; not claimed to be realizable by actual prime leaves or UPNs. More generally C_(j+l,k,d)<=C_(j,k,d) C_(l,k,d) by a canonical two-part partition. For all these statements the same fixed cutoff is used.

### A3. Escaped mass requires weighted JOINT divergence

Extract from any divergent distinct UPN sequence a->infty (v2 balance bounds count at fixed a; fixed count gives finiteness). Diagonalize odd component membership; recurring set C*, F(C*)<=2 and delta=ln(2/F(C*))>=0. Uniform reciprocal tightness implies delta=0 by taking logs at each finite cutoff then sending cutoff to infinity. Therefore delta>0 implies for EVERY fixed j,k,d,B0, C_(j,k,d)(n;B0)->infty; bounded subsequence contradicts theorem A1. The small-cutoff version is important: unlike j=1, cannot automatically discard a finite collection of bases in the sum of weights of higher tuples without changing its bound, but the proof works directly on the truncated alphabet.

Fix any real A>0, eta>=0, integers j,d,B0>=1 with B0>=2. Define high capacity by N_I[d]>A Q_I^eta. Then
 sum_(I high,|I|=j,all q>B0) w(I) -> infty                    (5)
when delta>0. Indeed choose k=ceil(eta)+2. The complementary tuple moment <= (A/j!)(sum_(q>B0)q^-2)^j <= A/(j! B0^j). If the high weight sum is bounded on a subsequence, the partition version of A1 contradicts delta>0. This strengthens earlier necessary arbitrarily large high cliques: even unbounded cliques with uniformly bounded tuple harmonic mass cannot support escape. Conversely fixed clique cap also suffices by earlier theorem, even if total weight unbounded; the criteria are different, not one implied by the other in general.

For j>=2, a concrete sufficient condition allowing unbounded clique size: high-capacity weighted degree
 D_q=sum_(I high, q in I, |I|=j) prod_(p in I minus q)1/(p-1)
 <=C/(ln q)^eps for fixed eps>0. Then j*sum_high w(I)=sum D_q/(q-1) is bounded by convergent prime series using elementary pi(x)<=9x/ln x and partial summation. This is another form of (5), not a bound proved for actual solutions. Under any criterion A1 and bounded pairwise overlap of odd component values, finiteness follows since full-mass recurring limit would have infinite support (finite support with F=2 contradicts positive binary factor in late hosts). Full-mass case remains open in general; no uniform joint capacity bound from actual valuation equation proved.

## B. Arbitrary unary-path source divisor estimate

Single-five balance E: (2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod P, a,e>=1, distinct ordinary primes outside{2,5}. Unique supply defines complete ordinary true-root trees in binary source. Focus on complete UNARY tree (one leaf, no branching), without assuming pure unit internal multipliers. Leaf s=2^h5^w-1 prime (h>=1,w>=0, if w=0 then h>=2 and prime). Internal row multipliers are m_i=2^g_i 5^v_i with g_i>=1,v_i>=0, in arbitrary order, any length including zero. Define H=sum g_i, W=sum v_i, M=2^H5^W, Baff recurrence Baff'=m_i Baff+1 starting0, so 0<=Baff<M. Put
 k=h+H, A=5^(w+W), D=M+Baff, L=H+3(W+w)+2.
Root p=A2^k-D divides 2^a+1; p>2^(k-1) since s>=3, h>=2 or w>=1, and D<2M. E0=max(A,D)<=2^L. This includes pure leaf with charged internal rows and mixed leaf with arbitrary charge. Credit sparse-trinomial-mass-20261211 and reservoir-distortion-joint-capacity-20261211 for the earlier pure-unit special case and divisor technique. New extension to arbitrary smooth unary paths with quantitative cost.

THEOREM B1:
 k < L+3+sqrt(2aL) (non-strict upper bound also suffices),
 log2 p <=4L+2sqrt(aL).                                      (6)
Proof: write a=uk+v,0<=v<k. Since A2^k=D mod p and p|2^a+1, p divides D^u2^v+A^u. Positive integer quotient z<=E0^u because p>=2^(k-1)+1 and numerator<=E0^u(2^(k-1)+1). Also 2^v divides A^u+zD, so 2^v<=E0^u(1+E0). Therefore
 p<=D^u2^v+A^u<=3 E0^(2u+1).
Since p>2^(k-1), k<L+3+2aL/k; if k>=L+3+sqrt(2aL), contradiction. Finally log2 p<=k+log2 A<=2L+3+sqrt(2aL)<=4L+2sqrt(aL) since L>=2. No restriction on a's parity, local charge, path shape or depth; primality is used below for Mersenne exponents, not needed for divisor inequality itself beyond actual odd prime label. Integer tests do not prove global mass bound by sampling.

### B2. Aggregate unary-root mass, not a per-path cap

Take ANY disjoint set U_P of actual binary true-root unary trees with pure leaf (w=0), including arbitrary positive five charges on internal rows. Let C_P=sum L_i over these trees. For real 2<=T<=a, all trees with L_i<=T have log2 p<=6 sqrt(aT) by (6). Their leaf exponents h_i are distinct primes (unique leaf supply), h_i<=k_i<=log2 p_i+1. Thus with K=8 sqrt(aT), their total root log mass <=K pi(K)<=1152 aT/ln a, using elementary pi(x)<=9x/ln x and ln K>=(ln a)/2. For high cost L_i>T, sum sqrt(L_i)<=C_P/sqrt(T). Hence
 sum_(U_P) log2 p <=1152 aT/ln a+4C_P+2sqrt(a) C_P/sqrt(T).  (7)
No count bound or per-path height ceiling on high-cost paths. If C_P=o(sqrt(a ln a)), take T=max(2,sqrt((1+C_P^2/a)ln a)); T=o(ln a), (C_P^2/a)/T->0, and T<=a eventually. Dividing (7) by a gives o(1). Thus all these root factors together have logarithmic mass o(a). This uses prime leaf exponents, not the unproved distribution of Mersenne primes. It permits unbounded nonunit counts and arbitrary mixed internal multipliers, provided aggregate cost is subcritical.

For ANY disjoint set U_M of unary roots with mixed leaf w>=1, let m=#U_M and C_M=sum L_i. Cauchy-Schwarz and (6) give
 sum_(U_M)log2 p <=4C_M+2sqrt(a*m*C_M).                        (8)
Also m<=X, where X is full binary five charge, since each mixed leaf consumes at least one. If m C_M=o(a), (8) gives o(a) (m=0 trivial). No assumption on leaf exponents being prime in mixed case. This is especially useful at bounded X: then C_M=o(a) suffices.

## C. Application to exact H2: arbitrary number of unary roots with aggregate budgets

Inherit previous reservoir theorem (a1f4178dc545f13b8ae1fb29d1cf888107515a02, section A): for ANY subset A_res of complete binary true-root trees, P_res=product of those roots, D_remaining=prod_(roots outside A_res)(1+log p/log ell_min), X=v5(2^a+1)+sum_binary v5(p+1), Y=floor(X log2 5), nu=v5(2^a+1), exact inequality
 a < nu log2 5 + D_remaining(log2 P_res+Y+6+log2(X+1)).     (9)
The original paper-level proof uses rational target 5^X/2^Y, exact telescoping and smooth-leaf geometric tails. Not new, no independent full re-verification. On a-divergent sequences with X=o(a), D_remaining<=Dstar, liminf log2 P_res/a>=1/Dstar.

Choose A_res ALL unary true-root trees, partition into A0 pure unit arms (pure leaf, every internal multiplier2), A1 other unary trees with pure leaf, A2 unary trees with mixed leaf. Let C_P=sum L_i on A1, C_M=sum L_i on A2, m=#A2. D_remaining is now a product over BRANCHED true-root trees only (empty product1).

THEOREM C1: class of exact balances is finite if on every a-divergent sequence in the class:
 X=o(a), D_remaining<=Dstar<1/kappa,
 C_P=o(sqrt(a ln a)), m C_M=o(a),
where kappa=32768/110702592000 is the inherited all-depth pure-unit logarithmic mass upper constant (sparse-trinomial-mass-20261211 section3 with A=B=1). In particular Dstar=10^6 permitted. Proof: by (7),(8) mass of A1 and A2=o(a), prior all-depth result limsup mass of A0/a<=kappa. Contradicts (9) since kappa<1/Dstar. Bounded a bounds odd component count by v2 balance; fixed component count finiteness (Subbarao-Warren Thm4, DOI10.4153/CMB-1966-018-4, elementary diagonal proof: fixed number of factors, stabilize or diverge each, remaining factors tend to1, eventually constant product must equal2, any extra component contradicts positivity). Therefore finite. Prior all-depth sparse quotient proof not independently rerun or kernel verified here. Alternative C2 avoids the all-depth result: use previous short pure-unit reservoir estimate (2+1000 a(1+log2 T0)/ln a) with T0=a^o(1), or o(log a) occupied dyadic depth bands below sqrt(a) and no others. Then A0=o(a); any fixed Dstar works. This makes both theorem and dependence explicit. Pure unit arms need not meet aggregate cost conditions; no a priori bound on their number or depth under C1. Nonunit unary roots may also be unbounded in number and depth under aggregate costs. Relative distortion is required only on branched trees, not all remaining nonunit roots as before. This is an additional finite class, NOT proof of forced budget bounds.

Necessary budget form: on a-divergent exact family with X=o(a), D_remaining<=Dstar<1/kappa, liminf max(C_P/sqrt(a ln a),sqrt(m C_M/a))>0. Otherwise a subsequence has both tending to zero and the preceding contradiction. No numerical lower constant evaluated. Under short-depth variant same with any finite Dstar. Thus with bounded branch distortion a quantitative amount of nonunit/charged unary complexity must grow. Both e parities and 8|e sibling apply. Universal branch distortion, relative transfer X/a and aggregate budgets remain unproved. No official R2 child closure.

## D. Verification / scope
check.mjs exact BigInt and rational finite regressions executed twice in connector runtime, identical output. Includes five known UPNs, actual valuation and tuple incidence controls, hierarchy pointwise/factorial sums, relaxed smooth labels and exact local prime leaves, light matching AM-GM, heavy-core factorial weights, arbitrary smooth unary affine formulas and source divisor congruences, known binary unary roots, integer size and aggregate inequalities. Large local labels are not classified as prime; finite tests are not proofs of asymptotic statements or H2 witnesses. Previous weighted sieve, reservoir and all-depth sparse quotient results explicit dependencies, not fully re-executed or kernel-certified this round. No Lean source, Lean kernel, axiom audit, official checker, submission or new official closure. Targeted review only, no global novelty claim or progress percentage. Sources: https://www.erdosproblems.com/1052 ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; Subbarao-Warren, Canadian Mathematical Bulletin 9 (1966),147-153. Report-only lightweight publication; prior ledger left intact. Open main obstructions: unconditional bound of some fixed-order C_j or exclusion of positive escaped mass otherwise, infinite full-mass recurrence, branch distortion and relative transfer/unary budget bounds.
