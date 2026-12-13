# Primitive source orders and the exceptional prime-quotient class

2026-12-14 JST. Paper-level partial result; no H2 closure or Lean verification. Applies to exact single-five balance (both e parities, including the sibling 8|e). Starting ledger blob 05de37aa06215ca17f878be29f3b20f3844cb692, targeted review of incomplete-orbit-divisor-removal-20261213, odd-order-sibling-traps-20261213, virtual-unit-run-screen-20261214. No archive-wide priority claim.

## 1. Statement

Let a,e>=1 and P be a finite set of distinct odd primes outside {5}, with

    (2^a+1)(5^e+1) product_{p in P}(p+1) = 2^(a+1) 5^e product_{p in P} p. (E)

All ordinary primes have a unique supplier and form disjoint descending source trees. For any complete root-to-leaf path p_0,...,p_(m-1) in the binary source forest, set p_m=1, h_i=v_2(p_i+1), u_i=(p_i+1)/(2^h_i p_(i+1)), C_i=((2^a+1)/p_0) product_{j<i}u_j and D=C_m.

THEOREM. For every epsilon>0, uniformly in E and in the path,

    a <= K_epsilon D^epsilon

except possibly the class a=b*l, b=2^t>=2, l>=7 an odd prime, and p_0=Q=(2^(b*l)+1)/(2^b+1) itself prime. The constant depends only on epsilon, not e, L, K, charge, number of roots, or branching. In particular, for every fixed B>0 any sequence with a->infty and D<=a^B is eventually in this exceptional class. No restriction on Mersenne sibling factors is needed.

## 2. Inherited analytic input and uniform summation

Use the prior theorem in Reports/incomplete-orbit-divisor-removal-20261213/PROOF.md (blob f672f9331b847c6fbaf528a6b5a6203380b5db7d): every valid ceiling interval of H consecutive positive exponents, with modulus C>1 odd and squarefree outside 5, has min(H,ord_C(2)) <= K_eta C^eta for every eta>0. Its proof uses the earlier weighted word certificate and Bourgain 2007, p.351, Theorem 2, DOI 10.1016/j.crma.2007.01.019. The analytic report and Bourgain theorem (including page image) were reread this turn, but the earlier weighted matrix certificate was not rerun.

Write k_i=a-sum_{j<i}h_j. Exact 2-adic budget of E gives sum_{p in P} v_2(p+1)=a because v_2(5^e+1)=1. Hence k_i>=h_i for actual path rows. Set d_0=1, d_(i+1)=(C_i+d_i)/2^h_i. The exact identity C_i p_i=2^k_i+d_i proves that d_i is an integer, gcd(C_i,d_i)=1, and 0<d_i<=C_i, strictly <C_i if C_i>1. At v=k_i, ceil(2^v/C_i)=p_i if C_i>1; at v=k_i-j, 1<=j<h_i, it equals (p_i+1)/2^j and is even. Equal consecutive coefficients yield actual pure binary paths. Coefficients are odd, squarefree outside 5 by unique supply, and increase by >=3 at a change. All consumed positive exponent phases (except initial C=1 phases) thus form valid intervals. Also

    2^H_path D=(2^a+1) F(path),  F(path)=product_{p in path}(1+1/p)<2.

In particular a-H_path<log_2 D. An initial coefficient C=1 consumes at most one high phase v>=3, since p=2^v+1, h=1 for v>=2, and no odd v>=3 yields a prime. The two low phases can be absorbed in constants.

LEMMA. If a prime q with ord_q(2)>=sqrt(a) divides C_0, or divides C_1 after an initial row of height 1, then a=O_epsilon(D^epsilon). In all subsequent plateaus ord_C(2)>=sqrt(a). If K_eta D^eta>=sqrt(a), then a<=K_eta^2 D^(2eta). Otherwise min(H,ord_C(2))<=K_eta C^eta<sqrt(a)<=ord_C(2), so H<=K_eta C^eta. Geometric summation of distinct coefficients gives total H_path<=1+K_eta D^eta/(1-3^(-eta)); hence a<=1+log_2 D+K_eta D^eta/(1-3^(-eta)). Take eta=epsilon/2. Bounded small a are absorbed in K_epsilon. No hypothesis on actual period completeness or repetition count.

## 3. Primitive-order witnesses

Zsigmondy's theorem for base 2 gives a prime of exact order 2d dividing 2^d+1 for every d>3. For odd composite u=oddpart(a), choose its least prime l and put d=a/l>=sqrt(a). For a>=32, d>3. The two primes of orders 2a and 2d both divide 2^a+1, are distinct and ordinary. At least one is outside the chosen root p_0 and divides C_0. Apply the lemma.

For any odd m>=7 whose source 2^m+1 supplies ordinary 3, v_3(2^m+1)=1 and all other ordinary primes are 1 mod 3. Since 5 does not divide 2^m+1, modulo 9 forces m=1 mod 6: m=3 mod 6 would give v_3>=2, and m=5 mod 6 gives (2^m+1)/3=2 mod 3 and hence an ordinary prime 2 mod 3 supplying 3 again. If (2^m+1)/3 is itself an ordinary prime q, then

    q+1=4(2^(m-2)+1)/3,

where the odd quotient on the right is 2 mod 3 and not divisible by 5. It contains an ordinary prime 2 mod 3, also impossible. This argument applies whether the source is a top-level plus source or an ordinary parent's row; it uses exact E only.

For a odd prime >=7, apply the preceding argument to 2^a+1. Its quotient by 3 must have >=2 distinct ordinary prime factors, both exact order 2a (because a prime and no overlap with 3). Thus the lemma applies. The odd-composite case was covered already.

For a=2^t>=32, all factors of 2^a+1 are ordinary and have order 2a. If at least two, use C_0. Otherwise the sole root is the prime p_0=2^a+1, and p_0+1=2(2^(a-1)+1); the first row has h_0=1. Put m=a-1. Its plus factor supplies 3 and no 5. Necessarily m=1 mod 6 as above. If m is composite, Zsigmondy gives two ordinary factors of orders 2m and 2m/l>=2sqrt(m), l the least prime factor of m. If m is prime, the quotient (2^m+1)/3 cannot be prime by the preceding argument, so has at least two ordinary factors of order 2m. In either case, whichever child p_1 is selected, at least one large-order ordinary factor enters u_0 and C_1. Its order >=2sqrt(a-1)>=sqrt(a). Apply the lemma. No assumption on the number of Fermat primes, and the proof covers the sole-prime Fermat source as well as composite ones.

Finally a=b*l with b>=2 a power of 2 and l an odd prime. If l=3 or 5, for all large a, b>3 and b>=a/5; primitive orders 2a and 2b give the desired witness at C_0. For l>=7, Q=(2^a+1)/(2^b+1) is odd and 5-free: b=2 yields Q=l mod 5 and b>=4 yields 5 not dividing 2^a+1. Each prime q|Q is ordinary and has order 2a or 2b. The latter would also divide 2^b+1, contradicting ordinary squarefreeness. Thus all prime factors of Q have order 2a. Unless Q is prime and selected as p_0, there is an ordinary q|Q distinct from p_0, giving the lemma. This proves the uniform theorem.

## 4. Additional base-scale gap for the exceptional class

Suppose a->infty, D<=a^B with B fixed, along actual paths. The theorem forces the exceptional class eventually, so C_0=2^b+1 and b<=B log_2 a. Among O_B(log a) coefficient plateaus there is one with H>>_B a/log a. The inherited estimate implies T=ord_C(2)=a^o(1) on that plateau (for any delta>0 choose eta with B eta<min(delta,1/2), so H>K_eta C^eta eventually).

Small true-root lemma. Let q!=5 be an ordinary prime dividing 2^a+1 and the plateau C. If H>=(q+2)T, then q|T. Indeed, at phases 1+jT (j>=2), the ceiling is y=1+2(2^(jT)-1)/C. Put M=(2^T-1)/C. Since q|C, (2^(jT)-1)/C = M(1+2^T+...+2^((j-1)T))=jM mod q. If q does not divide M, among q consecutive j values there is an odd y divisible by q, and y>q since j>=2 and 2^T-1>=C. An interval of H>=(q+2)T contains q such consecutive j values, a contradiction. Thus q|M, i.e. q^2|2^T-1 because q|C. On the other hand, putting d=ord_q(2), one has v_q(2^d-1)=1: d|2a and q divides 2^a+1, not 2^a-1, so q^2|2^d-1 would force q^2|2^a+1, forbidden by E. LTE now implies q|T/d, hence q|T.

If b>=4, every prime of 2^b+1 is an ordinary true root, simple, and divides C. On any subsequence with b<=(1-delta)log_2 a for fixed 0<delta<1, all those primes satisfy q<=a^(1-delta)+1, so H>=(q+2)T eventually. Then 2^b+1 divides T, whence b=o(log a). For b=2 the same conclusion is trivial. Thus b/log_2 a has no limit point in (0,1): every subsequence bounded away from 1 on the low side has b/log_2 a->0. No bound on b itself or on the remaining exceptional prime-quotient class is asserted. This small-root argument does not require finiteness of Wieferich primes.

If desired, the previous Mersenne-packet theorem also forces an odd-order sibling divisor R>=a^(1-o(1)) disjoint from C_0, hence D>=(2^b+1)R and b<=(B-1+o(1))log_2 a. This is inherited from odd-order-sibling-traps-20261213 and is not needed for the main theorem.

## 5. Verification / scope

Exact local Python check.py run twice with identical output in check.log. It covers modulo-9 and quotient identities, small primitive-order regressions, Fermat first-row identities, unit-run lifts, and 9 path states from known UPN controls with a 5 component. The initial regression included 6, which has no 5 component and does not satisfy E's e>=1 premise; it was removed rather than changing the theorem. Finite tests do not replace Zsigmondy, the analytic input, or the symbolic proof. New Lean/kernel/official submissions: none. No universal upper bound for D, L, K, a, e; H2 and Erdős 1052 remain open. The advance is the complete elimination of polynomial-cofactor escape outside the explicitly described prime-quotient class, including all odd a and all pure dyadic a. Superpolynomial-cofactor escape remains unrestricted.

External sources: Zsigmondy's theorem (e.g. https://oeis.org/A064078, base-2 primitive divisor exceptions); J. Bourgain, C. R. Acad. Sci. Paris, Ser. I 344 (2007), 349–352, https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf (Theorem 2, p.351). Official H2 definition and four open children at https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .