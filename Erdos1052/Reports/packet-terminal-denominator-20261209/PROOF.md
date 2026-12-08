# Erdős 1052: Packetwise escape of all terminal denominators, and two independent costly paths

**Date:** 2026-12-09 JST. **M** = all-size paper deductions; **C** = exact finite arithmetic audit; **O** = assigned H2 and original Erdős 1052 OPEN. No new Lean compilation, official checker run, or official submission.

## 1. Exact scope, attribution and previous facts

The unchanged assigned H2 declaration is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`; it demands a uniform upper bound on `a=v2(n)` under its original restrictions, `e>=41` and **both** permitted parities of `e`. Its source is `Erdos1052/Reports/h2-further-proof-20261207/TARGET_H2.txt` (blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`). We work under the wider exact necessary equality

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
      =2^(a+1)*5^e*prod_(p in P)p,                 (E)

where `a,e>=1` and `P` is a finite collection of distinct ordinary primes (other than 2,5). Ordinary valuation one implies each prime has exactly one supplier, either a true source or one larger ordinary parent. The resulting ordinary-prime forest has disjoint complete strictly descending trees.

**Inherited, not re-proved or claimed novel:**

1. `Reports/terminal-denominator-uniform-20261209/PROOF.md`: a uniform explicit function `R(N)` for every `N>=2` such that every actual complete ordinary prime path whose terminal rational denominator `D_gamma<=N` has root `r<R(N)`. No charge/e/depth/branch bound. Here the path starts with `x0=1`, each actual row `p+1=m*p_child` uses `x_next=(x+1)/m`, and the terminal virtual child is `1` (not a prime).
2. `Reports/child-frontier-leaf-cap-20261208/PROOF.md`: exact cyclotomic decomposition for `a=2^k u`, `u` odd, `Q_d=Phi_(2^(k+1)*d)(2)=Phi_(2d)(2^(2^k))`; for actual squarefree ordinary sources, primes in packet `Q_d` have exact order `2^(k+1)*d`. The order proof is repeated below for clarity. The previous paper also gives degree and immediate-child constraints, which are not claimed new here.
3. `Reports/two-path-witness-20261205/PROOF.md`, section 5: for every integer `B` there exist **effectively computable** `A0(B), L(B)` such that any actual exact E with `a>=A0(B)`, under **any** vertex-disjoint leaf-started ordinary-prime path partition, contains two paths beginning at distinct leaves <=`L(B)` and reaching distinct vertices >`B`. Its proof relies on an unrestricted finite rational gap for one prime ray and the uniform high-leaf tail, not on bounded leaves or e.
4. `Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md`: the unrestricted irrationality of infinite normalized prime rays, an input of the two preceding bounds. No multi-ray irrationality or independence is asserted.

The *new* deductions are to apply the first and third results **simultaneously** to each of the dyadic cyclotomic packets, obtain an all-packet terminal-denominator/degree allocation, and upgrade two-cutoff paths to two high-terminal-denominator paths. The modular-3 packet corollary is elementary and is compared with the inherited unique-3-supplier argument. This is not a claim of independent verification of all earlier Lean/paper lemmas or of global scientific priority.

## 2. Every prime root in a dyadic packet has a large order

Fix `k>=3`, `b=2^k>=8`, odd `u>=1`, `a=b*u` and `X=2^b`. For every positive divisor `d|u`, put

    Q_d=Phi_(2d)(X).

Since `u` is odd, the cyclotomic identity gives

    2^a+1=X^u+1=prod_(d|u) Q_d.                 (1)

Every `Q_d` is an integer greater than 1. Indeed `Phi_(2d)` is a monic integer polynomial of degree `phi(d)>=1`, and as a complex-root product `Q_d=prod_(primitive zeta)(X-zeta)`; every factor has modulus strictly greater than `X-1>1`. Therefore

    Q_d > (X-1)^phi(d).                         (2)

In the (E) domain the binary source has no factor 5 since `b` is divisible by 4 and `X^u+1 = 2 mod 5`. It has no repeated ordinary prime factor: a repetition on the left of (E) would conflict with valuation one on its right. Thus the prime factors of all `Q_d` are ordinary, squarefree, and disjoint across packets.

Take **any** prime `p|Q_d`. Since `p|2^(bd)+1`, its order of 2 has the form

    ord_p(2)=2*b*f,  f|d.                        (3)

Indeed the order divides `2bd` but not `bd`, so it has exactly the 2-power `2b`. The element `2^(bf)` is then of order 2, hence equals `-1 mod p`, giving `p|2^(bf)+1`. If `f<d`, the factorization (1) applied with `f` in place of `u` puts `p` in some packet `Q_g` with `g|f<d`, as well as in `Q_d`. Then `p^2|2^a+1`, contradiction. Hence `f=d` and

    ord_p(2)=2*b*d.                              (4)

Since `k>=3`, this implies `p=1 mod 8`; by the quadratic-residue supplement `(2|p)=1`, so `2^((p-1)/2)=1 mod p` and the order divides `(p-1)/2`. Consequently

    **p = 1 mod (4*b*d),  hence p>=4*b*d+1.**    (5)

No primitive-divisor existence theorem, unproved Fermat factorization, or size cutoff is used. The squarefree condition coming from **actual (E)** is essential; the claim is not made for arbitrary composite `2^a+1` outside (E).

## 3. The packetwise terminal-denominator escape theorem

Let `D_gamma` be the reduced terminal denominator of **any** complete path from a true binary source root `p`. Fix `N>=2` and the inherited explicit `R=R(N)`.

**Theorem A.** For every `d|u` satisfying `4*b*d+1>=R`, and **every prime root** `p|Q_d`, all complete paths `gamma` from p satisfy

    D_gamma>N.                                     (6)

Proof: Equation (5) gives `p>=4bd+1>=R`, whereas any path with `D_gamma<=N` would give `p<R`. This is impossible. Since each `Q_d>1`, it has a prime divisor; distinct `d` give disjoint roots. Therefore, writing `H_N` for the number of binary source roots whose **every** complete path has terminal denominator >N,

    **H_N >= #{d|u : 4*b*d+1>=R(N)}.**            (7)

In particular, for fixed N and sufficiently large k, ALL binary source roots have all terminal denominators >N, uniformly in odd u and e. For fixed k, all packets with sufficiently large d have this property. If `k` is bounded but the odd part `u` grows, the number of independent expensive source components grows at least by the number of divisors d crossing the explicit threshold; this number need not tend to infinity for e.g. prime u.

**Theorem B (degree mass, complementary).** Let `G_N` be the set of packet indices d|u such that **every prime root** p|Q_d has **at least one** complete path gamma with terminal denominator <=N. Then

    sum_(d in G_N) b*phi(d)
       < (b*log_2(R(N)!))/log_2(2^b-1)
       <= (8/7)*log_2(R(N)!).                  (8)

(The last inequality is strict if one uses `2^b-1>2^(b-1)`; `b/(b-1)<=8/7` for `b>=8`.)

Proof: By the terminal bound all roots in these packets are <R. Their disjoint source products satisfy `prod_(d in G_N) Q_d <= prod_(prime p<R) p <=R!`. By (2), `(2^b-1)^(sum_G phi(d))<R!`, proving (8). Since `sum_(d|u)phi(d)=u`, the total binary-source cyclotomic degree **assigned to packets containing at least one high-terminal root** is at least

    a - (8/7)*log_2(R(N)!).                    (9)

For any sequence of actual E balances with `a->infinity` and `k>=3`, at least `a-O_N(1)` of the `a` binary cyclotomic degree belongs to packets with a high-terminal root. This **degree** statement does NOT say that the total prime count, number of leaves, total 2-adic row mass, or e is bounded. It does not say every root of these packets is expensive, unless (6) separately applies. The theorem does not rule out a single very large prime factor per packet.

## 4. Three-supplier position and even direct five charge outside the base packet

Under (E), `X=2^b=1 mod 3`, so `Q_1=X+1=2 mod 3`. For odd `d>1`, `Phi_(2d)(1)=1`, because evaluating `t^d+1=(t+1) prod_(f|d,f>1) Phi_(2f)(t)` at t=1 gives the product of positive integers equal to 1. Therefore

    Q_d=1 mod 3 for d>1,  and Q_1=2 mod 3.     (10)

Each ordinary `p=2 mod3` supplies 3 in its row `p+1`. Ordinary unique supply allows at most one such p in all of P. Since `Q_1=2 mod3` and is a squarefree ordinary product, it has an odd number of such roots, hence exactly one `r0|Q_1`. All other ordinary primes except the vertex 3 itself are `1 mod3`, including every root of `Q_d` for d>1 and all their ordinary children. Moreover `3|5^e+1` when e is odd, which would supply 3 a second time; thus an actual (E) with k>=3 necessarily has **even e**. This parity exclusion is inherited from the older 3-supplier argument, not newly proved here.

Fix a root `p|Q_d`, `d>1`. Its 2-adic order (4) makes `p=1 mod8`, so `v2(p+1)=1`. Write the complete first row as `p+1=2*5^w prod(children)`; none of its children is 3, and each is 1 mod3. Reducing modulo 3 yields

    -1 = (-1)^(1+w) (mod 3), so **w is even**.    (11)

Thus an actual direct five-charged root outside the base packet has `w>=2`. In any binary-source forest with total five charge `X_2=sum_(binary ordinary vertices) v5(p+1)`, at most `floor(X_2/2)` roots from d>1 can be directly five-charged. The statement says nothing about charges deeper within these components and is NOT a uniform bound on X_2 or the number of leaves. The inherited mod-3/unique-supplier argument already supplies much of the rigidity; packet localization and terminal statistics are the emphasis here.

## 5. Two independent high-denominator paths in EVERY partition

Define an ordinary-prime path partition by selecting at each nonleaf ONE ordinary child and taking maximal chains in the selected-edge graph. This partitions all ordinary vertices into disjoint chains starting at distinct genuine leaves and ending at actual prime tops. Every chain can be considered as a complete path with virtual terminal 1, starting rational shadow x=1 at its own top; its multipliers include any unselected sibling factors. Such local chains need NOT start at true source roots, but the all-charge terminal bound applies to them.

Fix N>=2 and set B=R(N). The inherited effective two-path-witness theorem gives computable A0(B),L(B) such that for all exact E with a>=A0(B), any leaf-started partition has two distinct paths, starting at leaves <=L(B), each reaching a prime >B. Each selected path then has top r>B>=R(N). If its terminal denominator were <=N, the all-charge terminal theorem would force r<R(N), a contradiction. Hence:

    **For every N>=2 there are effective A_N,L_N such that**
    **a>=A_N -> every leaf-started disjoint path cover contains**
    **two distinct leaf-to-top paths, each with terminal D>N,**
    **and both leaves <=L_N.**                       (12)

This bound holds uniformly for all e and all X, independent of tree depth, number of leaves, exceptional multipliers or branching degree. It is a new logical combination of TWO inherited all-size lemmas, not an independent proof of the underlying one-path irrationality or two-path cutoff theorem. The two paths may belong to the SAME true source component or to different components; source-colour separation is not established.

## 6. Literal H2, recent factoring status and barriers

The literal H2 2-adic filter excludes valuations k=2..19,21..23,25..32, but **does not exclude k=20 or k=24**, nor k>=33; it also permits some k=0 and k=1 cases subject to its other filters. These two holes are important: the domain is NOT merely `v2(a)>=33` in its high-dyadic branch. The factor database https://www.fermatsearch.org/factors/composite.php reports F20 and F24 composite but without known explicit prime factors; this is reported source status, not a theorem about unitary perfect numbers. The all-packet order bound and escape theorem avoid needing such a factorization and apply to k=20,24 and beyond.

**Unresolved:** Theorem A forces many denominators to be LARGE, but it does not prohibit this. Theorem B quantifies the location of source degree mass and says nothing about leaves or exceptions being bounded. Theorem (12) forces TWO costly independent paths but cannot preclude two or more rationally correlated long prime rays. No contradiction with (E) has been established for arbitrary a,e, nor the leaf uniform bound or the internal-exception bound in merged Left to Solve [PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273). Fixed-e finiteness, absolute assigned H2 and general Erdős #1052 remain OPEN. Any later proof will need a global mechanism coupling these compulsory high-denominator paths to the exact two-source balance.

## 7. Verification and references

Reproducible pure-Python exact arithmetic script `check.py` verifies integer cyclotomic packet decompositions, lower bounds, mod 3/5, sample prime orders and the H2 filter holes; it does not enumerate H2 instances, check infinitary statements, or constitute formal verification. The `verification.json` reports the exact runs and does not fabricate Lean success. No historical source, branch, open PR or Lean file was overwritten.

External status: https://www.erdosproblems.com/1052 (open); https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean (open formal statement). Classical source: M. V. Subbarao and L. J. Warren (1966), https://doi.org/10.4153/CMB-1966-018-4. For the optional historical primitive-divisor theorem, https://mathworld.wolfram.com/ZsigmondyTheorem.html, but it is not needed anywhere in Theorems A–B.
