# Adaptive dyadic alphabet: effective simultaneous exponent caps

2026-12-04. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Status: paper proof, exact regression tests; not a proof of original H2. The theorem below removes any height bound on two commonly used dyadic multipliers and permits arbitrarily many vertices using either multiplier. It applies to both parities of e and even to exact balances outside H2.

## 1. Definitions and precise statement

Assume a,e>=1, P a finite set of distinct primes other than 2,5, and

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.  (E)

Every ordinary prime is supplied exactly once, by valuation in (E). Orient an edge from p to its ordinary child q dividing p+1. Since q<= (p+1)/2<p, these edges give a finite forest; each ordinary prime has at most one ordinary parent. Roots supplied by the two original sources determine disjoint complete descendant forests D2,D5. Write h_p=v2(p+1), t_p=v5(p+1), F(S)=prod_{p in S}(p+1)/p. We work with S=P or either complete source forest. All ordinary child labels of a member of S belong to S.

Choose arbitrary positive odd h1=1 mod 4, h3=3 mod 4, with no bound on their values. Define

    K(S;h1,h3) = #{p in S : t_p>0 or (t_p=0, h_p odd, h_p not in {h1,h3})}.

Let m(S)=#{t_p>0}; let d(S) be the number of pure odd-h vertices minus the sum of the largest multiplicities of a single h in each of the two odd residue classes mod 4 (maximum of empty class is zero). Then min K=m(S)+d(S). The choices h1,h3 attaining the minimum may differ across solutions.

**Theorem A.** There is an explicit computable function B(K) such that every (E) with K(P;h1,h3)<=K satisfies max(a,e)<B(K), uniformly over ALL choices of h1,h3. No bound on their magnitudes, on X, or on the number of vertices using the two multipliers is assumed.

**Theorem B.** Let X=v5(2^a+1)+sum_{p in D2}t_p. If X<=X0 and d(D2)<=D0 then a has a computable bound depending only on X0,D0. No restriction on the five-source dyadic alphabet or the magnitudes of the selected binary-source multipliers is required.

## 2. Exceptions and two multiplier witnesses

At most one ordinary prime in P is 2 mod 3: each such p contributes a factor 3 to the left of (E), while the right has at most one. Let B3 be that prime, if present, together with 3 if present. Thus |B3|<=2. If p has t_p=0 and p and all its ordinary children lie outside B3, then p and all its children are 1 mod 3. The relation p+1=2^h_p prod(children) gives 2=2^h_p mod3, so h_p is odd. Each bad child in B3 has at most one ordinary parent. Therefore globally at most four pure vertices have even h. This includes all parities of a,e; no odd-e restriction was used.

Fix K(S;h1,h3)<=K. Call a vertex regular if t_p=0, h_p in {h1,h3}, and it has exactly one ordinary child. Let T be the exceptional set (all nonregular vertices). There are at most K+4 vertices with a disallowed multiplier (mixed, disallowed odd, or pure even). A leaf not among these has p=2^h1-1 or 2^h3-1, at most two possibilities. Thus the number of leaves L_S<=K+6=:L. The number of branch vertices (at least two children) is at most L_S, since in a finite forest sum(deg_child-1)=-#roots. Counting T by disallowed multipliers, the at most two remaining leaves and branch vertices gives |T|<=2K+12. This counts all branches, even of unbounded degree.

For each allowed multiplier actually used at a regular vertex in S, mark the least prime label using it as regular. Adjoin these at most two witnesses to T to form event set E_S, with |E_S|<=J:=2K+14. Witnesses are crucial: their first appearance bounds the multiplier even when its value varies across solutions.

## 3. Uniform finite regular blocks

Following a regular vertex upward from its child q to the regular parent p gives p=2^h q-1. Regular p is not 0 mod5 (ordinary prime) and not 4 mod5 (t=0). The starting child q may be 4 mod5. After the first regular step the allowed residue graph is exactly

    r=1: h1 -> 1, h3 -> 2
    r=2: h1 -> 3, h3 forbidden
    r=3: h1 forbidden, h3 -> 3.

For a starting child 4, the first step can give 2 or 1. This follows from 2^h1=2 and 2^h3=3 mod5. After that initial step, only the loops at 1 and 3 and the directed transitions 1->2->3 can occur. Hence a whole finite regular segment has at most FIVE maximal constant-multiplier blocks, including the first step: h1 loops, h3 switch, h1 switch, h3 loops, plus at most one initial block. This is independent of the actual values of h1,h3.

For a block of multiplier M=2^h starting at prime r, the map x->Mx-1 mod r is a permutation (r odd). Its orbit from 0 returns to 0 in at most r steps. The actual integer path is strictly increasing, so this return would give a composite multiple of r. A prime block has fewer than r steps. In particular its final value is at most r M^r. Define g(x)=x(x+1)^x for integer x>=3, and C(B)=g iterated five times at B. These are monotone, explicitly computable integers.

**Prefix stabilization lemma.** If N>=C(B) and no event in (B,N], every prime in S<=N is <=C(B). Indeed, trace its regular children downward until an exceptional vertex r; if the original vertex is exceptional take it itself. All labels on this finite path are <=N, so r<=B. Each regular multiplier along it has a least-use witness <=N, hence <=B. Thus M<=witness+1<=B+1. Starting from r<=B, the block estimate gives at most g(B) after one block, at most g(g(B)) after two, etc. Five blocks suffice. Therefore the prefix <=N equals the prefix <=C(B). This proves a finite-height cutoff without assuming any bound on the two selected multiplier values or on the regular path length. It also holds for S empty.

## 4. Rational gap and uniform tail

Every tail vertex p>N is on an upward path from some leaf, and every such path is unique above its leaf (unique ordinary parent). Multiplying the tail factors over all leaf paths can only overcount. On a path, p_next-1 >=2(p-1); if p0>N is the first tail member, c=p0-1>=N. The tail factors are bounded by the product for 1+2^i c. That product telescopes because (2+2^i c)/(1+2^i c)=(1+2^(1-i)/c)/(1+2^(-i)/c); its finite value is less than 1+2/c. Thus

    F(S_{>N}) <= (1+2/N)^L.

For N>=4L, the binomial bound (1+x)^L<=1/(1-Lx), x=2/N, gives F(S_{>N})<=1+4L/N. As F(S)<2 from (E),

    0<=F(S)-F(S_{<=N}) <= 8L/N.  (1)

Suppose T is a rational target with F(S)<T<=2 and reduced denominator <=Q. Define D(B)=C(B)^C(B), R_Q(B)=64 L Q D(B). The denominator of F(S_{<=C(B)}) is at most D(B). If (B,R_Q(B)] contains no event, prefix stabilization gives

    T-F(S_{<=R_Q(B)}) >= 1/(Q D(B)),  (2)

by positive integer cross multiplication; no assumption of numerator/denominator coprimality of individual factors is needed. If T-F(S)<=6/R_Q(B), then (1) gives the opposite upper bound (8L+6)/R_Q(B)<1/(Q D(B)). Contradiction. Consequently every interval (B,R_Q(B)] must contain an event whenever that target error bound holds.

Let A_Q(K) be the result of J+1 iterations of R_Q starting from B=3, using L=K+6,J=2K+14. R_Q strictly increases B. If a single target T with denominator <=Q satisfies T-F(S)<=6/A_Q(K), all J+1 disjoint consecutive intervals contain events, impossible. Hence in such a forest

    T-F(S)>6/A_Q(K).  (3)

The constants are intentionally very coarse. These are recursively defined finite integers; their tower-sized decimal expansions are not computed.

## 5. Application to exact two-source balance

First take S=P,T=2,Q=1. Formula E gives F(P)=2/[(1+2^-a)(1+5^-e)]. If min(a,e)>=A_1(K), then

    0<2-F(P)<=2(2^-a+5^-e+2^-a*5^-e)<=6/A_1(K),

using 2^n>=n. This contradicts (3), so min(a,e)<U:=A_1(K).

For the separate sources write H=1+sum_D5 h. The exact dyadic and five-adic balance gives sum_P h=a, sum_P t+v5(2^a+1)=e, since v2(5^e+1)=1. Ordinary cancellation yields

    T2=(1+2^-a)F(D2)=5^X/2^(H-1),
    T5=(1+5^-e)F(D5)=2^H/5^X.

Both targets are >1 (positive source exponents, F>=1); their product is 2. Hence both <2, X>=1, 2^(H-1)<5^X<2^H, H<=3X, X<=e. Also H<=a+1 and 2^(X+1)<=5^X for X>=1, so X<=a. Reduced denominators are at most 2^(3X) and 5^X respectively.

Take Q=40^U. If e<U, the denominator of T2 is <=Q and T2-F(D2)<2*2^-a. If a>=A_Q(K), this contradicts (3), since the binary forest has K(D2;h1,h3)<=K. If a<U, the denominator of T5 is <=Q and T5-F(D5)<2*5^-e, so e>=A_Q(K) is likewise impossible. Thus Theorem A holds with

    B(K)=max(U,A_(40^U)(K)), U=A_1(K).

All constants depend only on K. In particular if a_j->infinity then m(P_j)+d(P_j)->infinity; not merely the maximum h or t.

For Theorem B, m(D2)<=X<=X0. Choose the two most frequent pure odd h values in their respective mod4 classes within D2, filling empty classes arbitrarily. Then K(D2)<=X0+D0. With Q=2^(3X0), the above binary-source argument gives directly

    a < A_(2^(3X0))(X0+D0).

If X bounded and a_j->infinity, the dispersion d(D2_j) must therefore diverge even when the modal h1,h3 themselves vary and grow without bound. A bounded-X sequence cannot be sustained by unlimited repetitions of only two appropriately chosen dyadic costs plus finitely many exceptions. In the unbounded-X branch, Theorem A excludes bounded total mixed count plus bounded dispersion, but either quantity can still diverge and the argument does not exclude that. No claim of an unconditional uniform bound on K or d has been established.

## 6. Comparison, exact verification, and remaining obligations

The general fixed-anchor finiteness in Reports/global-budget-20261204/ANCHORS.md counts each ordinary h=3 unary vertex as nonchain. Here repeated pure h1 or h3 unary vertices are free, even if both chosen h values vary between configurations, so the boundedness premise is different and weaker in that respect. We do not claim existence of new actual H2 solutions in this larger structural class. The uniform cutoff uses the finite residue graph and explicit witness events, not a new irrationality claim for multiple arbitrary infinite rays. For all-size prime paths with multiple h values in the same residue class, the mod5 graph no longer fixes the multiplier on loops; experimental modular graphs with h in {1,3,5} retained branching SCCs. That approach did not prove finiteness for general h. No claims concerning irrationality of arbitrary infinite products were used.

Consulted latest common ledger blob 5de1fa3b581c1a67bbcb77c0ee4a479ba256cdf5, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW, pinned exact H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, reports global-budget, supply-and-anchors, all-divisor-power-charge and packet-charge-distribution. Not an exhaustive re-review of every archived proof or literature-priority claim. The prior source split and leaf-path telescoping are inherited/reproved; the event and adaptive-alphabet bounds are the new steps relative to these checked records.

Reproduce: python audit.py; compare output to verification.json. Two local runs matched byte-for-byte. 900 modular-class checks, 20 reachable automaton states (max five blocks), 2672 affine permutation orbit checks, 17424 exact rational tail cases, 3876 cutoff comparisons, 144 alphabet configurations on three actual known balance controls. These are arithmetic regressions, not the proof of the universal forest theorem; the proof is Sections 1-5. New Lean file covers six arithmetic sublemmas only; original H2, forest event count bridge and whole cutoff proof are not yet formalized. Local Lean and Lake unavailable. The active repository CI result must be checked separately. Neither official submission nor assignment changed.
