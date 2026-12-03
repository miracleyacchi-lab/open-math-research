# Erdős 1052 — uniform charge caps from paired cyclotomic packets

2026-12-03 JST. M = paper proof, C = executed exact arithmetic regression, P = uncompiled Lean candidate, O = open. **Original H2 is not proved.** This run addresses the bounded/unbounded transfer separation without assuming bounded X, and gives a new uniform bound on odd-exponent multiplicities in the multi-prime branch. Neither result asserts the missing uniform local charge bound.

## 0. Scope, definitions, and provenance

Target ID: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`; unchanged official proof path `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`. The restored display `target_from_log.txt` is copied from the preceding local research, not authenticated upstream source. Previously recorded parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at commit `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`; reported pinned mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1). These are historical references, not newly fetched files. Ten accessible earlier ZIP manifests (139 entries) were checked; see prior_integrity.txt. The preceding persistent-core report and nested-divisibility report were read. Novelty is relative to accessible material, not a claim about all unpublished research. No remote communication was attempted.

As in inherited K05/K06, assume positive a,e, ordinary distinct primes P excluding 2 and 5, and the exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.  (E)

Write h_p=v2(p+1), t_p=v5(p+1). Every ordinary prime has exactly one supplier; ordinary factors of both sources and of all p+1 are squarefree and do not overlap. Every ordinary child of p is smaller than p. Thus the ordinary vertices partition into disjoint complete source forests D2 and D5, and disjoint source factors select disjoint complete packets of ordinary descendants. Define c=v5(2^a+1), X=c+sum_D2 t_p, Y=sum_D5 h_p, F(S)=prod_S(1+1/p). Then

    F(P)=2/((1+2^-a)(1+5^-e))<2,
    F(D2)=5^X/(2^Y(1+2^-a)),
    F(D5)=2^(Y+1)/(5^X(1+5^-e)),
    Y=floor(log2(5^X)), X>=1, e>=X, a>=Y>=2X.

The results in Sections 1–3 hold on this entire exact-balance domain. Section 4 uses 8∤e, an original H2 hypothesis. We do not strengthen the official target or claim a new proof of its normalization. All ordinary packets have F>=1, and any collection of disjoint packets has product <2 by (E).

## 1. Cyclotomic normalization and paired packets

For either source let B=2 or 5, n=a or e, n=b*u where b is a power of 2 and u is odd. Define for odd d>=1

    C_d(x)=Phi_{2d}(x)=prod_{k|d}(x^k+1)^{mu(d/k)},  x=B^b,
    N_d(x)=C_d(x)/x^phi(d).

In particular C_1(x)=x+1. These positive integer factors multiply to B^n+1 as d ranges over all divisors of u. Since ordinary prime supply is unique, every C_d selects a disjoint complete forest S_d. The packet may include smooth factors 2 or 5; do NOT discard them from the budget. Define

    A_d=v2(C_d(x))+sum_{S_d} h_p,
    T_d=v5(C_d(x))+sum_{S_d} t_p.

Cancellation of all nonroot ordinary factors gives C_d(x)F(S_d)=2^A_d 5^T_d. On the binary side sum T_d=X. On the five side sum A_d=Y+1 (v2(5^e+1)=1). This includes the base packet d=1. No root-count, depth, leaf-count, or size bound is used. The following elementary cyclotomic identities are central:

    C_d(x)=C_rad(d)(x^(d/rad(d))),
    C_d(x) C_{dr}(x)=C_d(x^r)  (r an odd prime, r∤d).

For the first, nonzero Möbius terms k are exactly k=(d/rad(d))*k' with k'|rad(d), and the signs equal mu(rad(d)/k'). For the second, pair the terms indexed by k|d and rk|dr in the Möbius product. The normalized versions hold because phi(d)= (d/rad(d))*phi(rad(d)) and phi(dr)=(r-1)*phi(d) when r∤d. If d=1 these identities still hold. Every grouped packet used below is a product of one or two original factors, and its ordinary forest is their disjoint union.

For any odd d and x>=2 put s(x)=sum_{j odd>=1} x^-j=x/(x^2-1). Each normalized Möbius factor is (1+x^-k)^(+1 or -1). By the elementary product inequality prod(1-v_i)>=1-sum(v_i), and 1/(1+v_i)>=1-v_i,

    1-s(x) <= N_d(x) <= 1/(1-s(x)).                 (1)

In particular N_d(x)>=1/3, since s(2)=2/3. Also s(x)<=2/x. These inequalities are uniform in all odd d, including d with arbitrarily many prime divisors.

## 2. M — A uniform total-transfer cap from a bound on EACH INDIVIDUAL packet

This is not the previous fixed-X theorem or the earlier bound on charge increments of a chain. We control the entire source with arbitrarily many cyclotomic factors, using a uniform bound on each packet's charge instead of on their sum.

Let W>=1 be an integer. For the binary source assume T_d<=W for every d|u. For the five source assume A_d<=W for every d|u. Define constants

    k=6 (binary) or k=2 (five), L=kW+4,
    g=2^(-kW-1), epsilon=g/4,
    C_k(W)=W * [(L-1)*2^floor((L-1)/2) + 2^(kW+3)].                 (2)

Then the respective total charges satisfy

    X <= C_6(W)             (binary),
    Y+1 <= C_2(W)           (five).                               (3)

In particular either uniform local cap bounds X, without an assumed bound on b, the number or multiplicity of primes of u, a, e, or the number/size of ordinary primes. On the five side X<=floor((C_2(W)-1)/2) by Y>=2X. W=0 cannot occur on either whole source, since X>=1 and Y+1>=1.

### 2.1. Large effective base: positive-charge group has a fixed ratio gap

A singleton packet or paired packet may be represented by C_R(B^M), where M is its effective base exponent; its normalized ratio N has (1). Let H,T be the sums of its A_d,T_d, and S its ordinary forest. It has A=2^D N or 5^D N where D is the corresponding integer degree times base exponent. Write delta=F(S)N. On the binary side delta=2^(H-D)5^T; on the five side delta=2^H5^(T-D). The charged direction w is T on binary or H on five. If M>=L and 1<=w<=2W, then

    1-epsilon <= N <= 1/(1-epsilon),  1/2<delta<4.

Indeed s(B^M)<=2/B^M<=epsilon and 1<=F(S)<2. Unique factorization gives delta!=1. For the binary side, if delta has denominator 2^j, delta>=1/2 implies 2^j<=2*5^w<2^(3w+1)<=2^(6W+1). For the five side, if the denominator is 5^j, similarly 5^j<=2^(w+1)<=2^(2W+1). For an integral delta the separation is at least 1. Therefore in both cases |delta-1|>=g. Since delta>=1-epsilon>1-g, this forces delta>=1+g. Using the upper bound for N gives

    F(S)>1+g/2, because (1+g)(1-g/4)=1+g/2+g(1-g)/4>1+g/2.   (4)

The strict bound holds since 0<g<1. If the group contains no ordinary primes but has positive charge, (4) is already a contradiction, so the argument covers that degeneracy. Any collection of n such disjoint groups has product >=(1+g/2)^n>=1+n*g/2, but <2. Thus n<2/g=2^(kW+2). Each contributes at most 2W, so their total charge is at most W*2^(kW+3). Zero-charge groups do not add to the total.

### 2.2. Partition into high-base groups and a uniformly bounded number of low-base exceptions

There are three exhaustive cases.

* If b>=L, keep each packet alone. Its effective M=b*d/rad(d)>=L.
* Otherwise, if an odd prime r>=L divides u, write u=r^j v, r∤v. For each d|v group the two factors C_d(x) and C_{dr}(x), using the second identity to obtain C_d(x^r). Its effective M=b*r*d/rad(d)>=L. For all remaining divisors d*r^i, i=2,...,j, keep them as singletons, effective M=b*(d/rad(d))*r^(i-1)>=L. These groups partition ALL divisors, each has size at most 2, and every positive group is covered by (4). Notice that the pairing avoids the problem of arbitrarily many squarefree factors with small effective base d/rad(d)=1.
* Otherwise b<L and every odd prime of u is <L. Keep each factor alone. A low-base packet satisfies M=b*d/rad(d)<L. The integer m=d/rad(d) is between 1 and L-1. The squarefree radical is a subset product of odd primes <L, of which there are at most floor((L-1)/2). The pair (m,rad(d)) determines d. Thus there are at most (L-1)*2^floor((L-1)/2) low packets, independent of u. Each has charge <=W; high packets are covered by (4).

Adding these contributions proves (3). The explicit constants are deliberately loose integer bounds, with no computational cutoff on d or n. In an arbitrary sequence of actual balances with X_j->infinity, BOTH max_{d|u_j}T_d on the binary source and max_{d|v_j}A_d on the five source must tend to infinity. Otherwise a bounded subsequence for either maximum contradicts (3). This is a uniform necessary condition and a reduction of the unbounded-X regime, not a proof that either maximum is uniformly bounded.

## 3. M — explicit a cap from the top binary packet and the transfer cap

For the binary side let H_top=A_u, the dyadic charge of just the packet indexed by the whole odd part u (not the sum over all packets). Let w_top=T_u. With D=b*phi(u), C_u(2^b)>=2^D/3 by (1), while its telescoping identity and F>=1 give C_u(2^b)<=2^H_top 5^w_top<=2^(H_top+3*w_top). Hence

    D <= H_top+3*w_top+2.

For every odd u, phi(u)^2>=u: for each odd prime p^j, (p-1)^2*p^(2j-2)>=p^j (use (p-1)^2>=p and j>=1), and multiply over distinct primes. The u=1 case is equality. Consequently

    a=b*u <= (b*phi(u))^2 <= (H_top+3*w_top+2)^2
                          <= (H_top+3*X+2)^2.                     (5)

Combining the five-side local bound (3) with H_top<=H produces a direct a bound without separately assuming bounded X:

    a <= [H+3*floor((C_2(W)-1)/2)+2]^2.

If a bound on binary packet T_d is available, one may instead use (5) directly with w_top<=W, giving a<=(H+3W+2)^2; this latter implication does not need (3). For bounded X with a->infinity, H_top necessarily tends to infinity. No statement that H_top is bounded in general is made, and (5) must not be interpreted as an absolute H2 cap.

## 4. M — uniform control of multiplicities in the multi-prime odd part

Here assume 8∤e, as in the original H2. Independently of a and X, the complete five source has

    F(D5)>=320/313.                                             (6)

If e odd then 3|5^e+1, giving F>=4/3. If e=2 mod4 then 13|5^e+1 and its descendant 7 are in D5, giving F>=16/13. If e=4 mod8 then 313|5^e+1, and 313+1=2*157, 157+1=2*79, 79+1=16*5. The three ordinary primes are distinct and prime by trial division, giving F>=320/313. These three cases exhaust 8∤e. The modular facts follow from 5=-1 mod3, 5^2=-1 mod13, 5^4=-1 mod313 and the odd-multiple identity; finite regression checks do not replace this proof.

For a binary packet d|u with an EVEN number of distinct prime divisors (including d=1), put M=b*d/rad(d), x=2^M. Assume M>=6. After replacing d by its radical as in Section 1, the term at k=1 in the normalized Möbius product has sign +1. The other terms are bounded by s'=sum_{j odd>=3}x^-j=1/(x(x^2-1)). Thus

    (1+1/x)(1-s') <= N <= (1+1/x)/(1-s').

For x>=64 the lower bound is >1 (equivalent to x(x^2-1)>x+1), and the upper bound is <=(1+1/64)/(1-1/(64*(64^2-1)))<320/313. If the total five-charge T_d were zero, N*F(S_d)=2^z for an integer z. Since N>1 and F>=1, z>=1 and F(S_d)>=2/N>2/(320/313). By (6) and disjointness this would give F(P)>=F(S_d)*F(D5)>2. Therefore every such positive-sign packet has T_d>=1. This is an all-range theorem, independent of W and X.

Now take ANY two distinct odd prime divisors r,s of u, with multiplicities i_r,i_s. The i_r*i_s packets indexed by r^i s^j (1<=i<=i_r, 1<=j<=i_s) are disjoint. Their effective M=b*r^(i-1)*s^(j-1) is at least 6 except possibly at (i,j)=(1,1),(2,1),(1,2): if i>=3 or j>=3, M>=9; if both >=2, M>=15. Hence

    i_r*i_s <= X+3.                                             (7)

This improves the prior fixed-b individual prime-power cap in this branch: it does not depend on the dyadic layer b or on either prime label. In particular if u has at least two distinct prime divisors then K=max_r i_r<=X+3. The preceding persistent-core report established Omega(u)-K<=X by its internal divisor-lattice charging argument. Combining, rather than counting that prior result anew, gives

    Omega(u)<=2X+3, tau(u)<=2^(2X+3)  (at least two distinct odd primes).

In that branch with X bounded all multiplicities are bounded even if b->infinity. If the odd prime labels additionally are <=R and b<=B0, it gives the explicit bound a<=B0*R^(2X+3). The odd prime-power branch and large prime labels/dyadic layers are not controlled by (7). This is a relative upper bound and structural reduction, not an increase in completion percentage.

## 5. Verification and limitations

Two independent programs were run: audit.py uses Möbius products and Fraction, while verify.py reconstructs each cyclotomic value and its degree by divisor-product and divisor-sum recurrences, and checks ratios by integer cross-multiplication. Both produce identical JSON. The paired grouping, separation and sign inequalities, degree bound, exceptional pair count, anchors and two known exact balances are regression-tested. The finite sample bounds are not proof of the infinite statements; the preceding arguments are the paper proofs. See verification.json, independent.json, run.log. The two known balances have e=1, outside H2. No new solution of H2 found or claimed.

Lean, Lake and Elan not available in this environment (environment.log); no pinned workspace or official checker found. CyclotomicChargeArithmetic.lean has six auxiliary candidate statements with proof scripts and #print axioms commands, no unproved declaration of H2. They cover selected arithmetic implications, not the full Möbius grouping and graph-to-H2 integration. The strict normalized gap lemma explicitly uses g<1; g=1 would give equality in its algebraic step. No Lean compilation or axiom audit occurred. New kernel acceptance: zero. No submission-ready file for the official goal exists. See UCRT64.md.

## 6. O — precise next obligations

Bounded X: e can be fixed along a divergent subsequence by earlier arguments, and the prior finite persistent source core theorem applies. Here (5) forces H_top->infinity, while (7) bounds all odd multiplicities on the multi-prime branch. Escaping primes, unbounded dyadic layers, prime-power odd parts, and infinite residual forests remain possible under the available arguments. In particular, bounded number of packets does not imply bounded vertices per packet.

Unbounded X: (3) proves a common necessary condition on the two exact source partitions, namely existence on EACH source of a cyclotomic packet with unbounded transfer charge. It remains to derive a uniform bound on at least one of these two maxima or eliminate simultaneous large-charge packets using their actual prime-order constraints and global non-overlap. Neither is done here. The original absolute upper bound remains open; no progress percentage increased. Do not simply enlarge the finite sample or enumerate more low-charge cases. No GitHub, lease, beat/note, submission, frequency or assignment change. All materials local and unpublished.

## Sources

- Accessible prior local `erdos1052_persistent_core_20261203.zip` (Section 2: Omega(u)-K<=X; Section 4: persistent core; Section 5: fixed-X finiteness of e), `erdos1052_nested_divisibility_20261203.zip`, and `erdos1052_pure_half_gap_20261203.zip` (normalization and exact packet conventions). Prior manifests checked, not re-counted as new results. See prior_integrity.txt.
- Cyclotomic identities and the Euler-phi inequality used here are proved in Sections 1 and 3; no unverified external Diophantine theorem is required.
- Historical upstream parent PR https://github.com/lefttosolve2/open-math-agents/pull/42923 (not fetched); target snapshot reference https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt (not fetched). The restored display is for reference, not a verified source file.
