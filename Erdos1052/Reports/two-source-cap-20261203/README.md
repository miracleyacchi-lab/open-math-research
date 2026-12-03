# Erdős 1052 — simultaneous two-source budgets and a logarithmic-product bound for even e

2026-12-03 JST. M = mathematical proof, C = exact executed finite verification, O = open. **The original H2 remains open.** This report keeps the exact target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` unchanged. Starting shared-ledger blob `67f410a7e45e03bc0d3826eec0a54a836c33d62c`; the previous `root-charge-budget-20261203/README.md` was recorded at blob `cb50063c8c4183b7a04728d1c23c9bbed0b581b2`. Its six local SHA256 manifest entries were checked, not counted as new tests. Previous exact forest normalization and mixed-root square-root inequality are inputs. The new primary result is a uniform explicit bound on even e as a function of the *logarithm* of the direct-child product, and a complete exclusion of even-e H2 with M5 <= 100000000. No literature-wide priority claim.

## 1. Exact normalization and notation

Use positive integers a,e and distinct ordinary primes P other than 2 and 5, satisfying the unchanged exact equation

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.   (E)

Ordinary-prime valuations imply each ordinary prime is supplied exactly once, including multiplicity. Edges from p to ordinary prime factors of p+1 descend. Thus D2,D5 are the disjoint complete forests reached from the ordinary prime factors (true roots) of the binary and five sources. Write p+1=2^h 5^w J_p, where J_p is the product of immediate ordinary children (squarefree, 1 if leaf). Write F(S)=prod_(p in S)(1+1/p). Put alpha=log_2 5, X=v5(2^a+1)+sum_D2 w, Y=sum_D5 h. The valuation identities give sum_P h=a, e-X=sum_D5 w. Cancellation of the ordinary labels gives

    F(D2)(1+2^-a)=5^X/2^Y,
    F(D5)(1+5^-e)=2^(Y+1)/5^X.

Each left side exceeds 1 and their product is 2. Consequently X>=1, X<=e, and Y=floor(alpha X). In particular alpha X<Y+1 and Y<alpha X. Also F(P)<2.

M2 is the product of J_p over all true ordinary binary roots. When e=b*v with b=1,2,4 and v odd, M5 is the product of J_p over the **nonbase** true five-source roots, excluding the complete fixed base tree from 5^b+1. This agrees with the preceding research definitions. Removing the true roots (and the five base tree when applicable) leaves a downward-closed forest B with root product M_i. Exact cancellation gives 2^H_B 5^W_B = M_i F(B) < 2 M_i; H_B and W_B are the sums of the two valuations over B. If e is odd and 3 is the base five root, the other forest or any part outside 3 has F<3/2 instead of 2.

Define r(K) to be the maximum number of distinct ordinary primes whose product is <=K, computed by multiplying the smallest primes 3,7,11,13,17,... (excluding 2 and 5). Each internal true root uses a distinct ordinary child. Therefore there are at most r(K) such roots if its direct-child product is <=K. No restrictions on deeper descendant count, leaf count, or depth are needed.

## 2. M/C: a uniform periodic upper bound for mixed-leaf exponents

Consider any ordinary prime leaf p=2*5^w-1, w>0. If w is odd then p is a multiple of 3 and p>=9, impossible. If w=2 then p=49, also impossible. Thus w even and w>=4, p>=1249. For each of the following 15 triples (r,o,z), the prime r is less than 1249, 5^o=1 mod r, 2*5^z=1 mod r. A prime leaf cannot satisfy w=z mod o, since otherwise it would have the proper divisor r.

    (7,6,2), (17,16,10), (23,22,20), (73,72,64), (79,39,10),
    (89,44,40), (113,112,12), (127,42,18), (281,140,26),
    (463,462,118), (617,616,204), (881,440,192), (911,455,345),
    (937,936,32), (991,495,317).

Use period P0=720720, divisible by 2 and every o. A is the set of positive representatives 1..P0 with even parity and not in any forbidden residue class. Let C(N) count allowed positive w<=N, S(N) sum these w (including representatives repeated periodically, without claiming that passing a filter proves primality). The exact complete enumeration in one period gives

    c0=C(P0)=144123,
    s0=S(P0)=51935048712,
    2*s0-P0*c0=-2231136.

For all t=0,...,P0, both implementations checked

    24 C(t)<=5t+48,      48 S(t)<=5t^2+96t,
    5 C(t)<=t+40,       10 S(t)<=t^2+70t.

The exact maxima of 24 C(t)-5t and 5 C(t)-t are 46 and 39. The two moment differences have maximum zero. This is NOT merely a finite exponent scan: for N=kP0+t, 0<=t<P0, exact periodic summation gives

    C(N)=k c0+C(t),
    S(N)=P0 c0*k(k-1)/2 + k s0 + kP0*C(t)+S(t).

If C(t)<=delta*t+c, S(t)<=delta*t^2/2+B*t, c0<=delta*P0 and s0-P0*c0/2<=P0(B-c), these identities give the same two bounds for every N. Apply to (delta,c,B)=(5/24,2,2) and (1/5,8,7). In particular, for ALL integer N>=0,

    C(N)<=5N/24+2, S(N)<=5N^2/48+2N,                       (W1)
    C(N)<=N/5+8,   S(N)<=N^2/10+7N.                        (W2)

For distinct mixed leaves, if n of them have total charge W, their increasing exponents obey i<=C(w_i)<=5 w_i/24+2. If n>=2, W >= (12/5)(n-2)(n-1). Thus

    n <= 2+sqrt(5W/12),                                   (W3)

also true for n<2. Similarly W2 gives n<=8+sqrt(2W/5). All statements cover arbitrarily large w. The sieve is an upper bound, not an assertion that a large mixed leaf is possible or prime.

For a mixed five-source root p=2*5^w J-1, w>0, p|5^e+1, the previous elementary square-root bound can be rederived: write e=kw+r0, 0<=r0<w. Then p divides 5^r0+(2J)^k, a positive integer, so (2J)^k>=p-5^r0>5^w. Hence w^2<e log_5(2J). In particular for J=1, 16w^2<7e since 5^7>2^16. Set N=floor sqrt((7e-1)/16). The count s_L and charge W_L of all mixed true five leaves are bounded by C(N),S(N), since labels and therefore exponents are distinct. With N<=(2/3)sqrt(e), W1 gives

    s_L<=2+sqrt(e)/7,
    W_L<=35e/768+(4/3)sqrt(e) < e/21+(4/3)sqrt(e).       (W4)

The inequalities 5/36<1/7 and 35/768<1/21 justify the rounded constants. These apply also for even e. No assumption on X or M5 was used here.

## 3. M1: even-e simultaneous budget and explicit cap

Assume e=b*v, b=2 or 4, v odd, and M5<=K. Each ordinary true five-source root has even order with dyadic part 2b, since 5^e=-1 modulo that prime. In particular it is 1 mod 4, so h=1. The fixed base component is 13->7 for b=2, with (H0,W0)=(4,0), or 313->157->79 for b=4, with (6,1). These complete components are forced by divisibility of 5^b+1 and unique ordinary supply. Remove them and all other true roots; let H_B,W_B be the below-root sums. Nonbase true roots with no children necessarily have w>0, because otherwise p=1. Thus they are all mixed leaves of section 2, not pure Mersenne leaves. There are s_I<=r(K)=r internal true roots. Cauchy--Schwarz and disjoint child products give for their mixed-root charge W_I

    W_I <= sqrt(e A), A = r(r log_5 2 + log_5 K).

Indeed sum w_i^2 < e sum log_5(2J_i) for positive w_i, and the number of summands is <=r. When there are no mixed internal roots both sides are nonnegative and W_I=0.

Exact accounting gives

    Y=H0+s_L+s_I+H_B,
    e=X+W0+W_L+W_I+W_B.

Use alpha X<Y+1 and H_B+alpha W_B<log_2(2K), to obtain the central simultaneous inequality

    e < W0 + [H0+1+s_L+r+log_2(2K)]/alpha + W_L + W_I.   (T)

This is strictly stronger in its growth order than the old separate e<M5 bound. Insert W4 and alpha>2. Since 4/3+1/14<3/2, and ell(K)=bitlength(K) satisfies log_2(2K)<1+ell(K), we get

    (20/21)e < (sqrt(A)+3/2)sqrt(e)+B,
    B=W0+(H0+4+r+ell(K))/2.                              (Q)

All terms are defined even when K=1. For integer-only bounds, set l5(K)=min{l>=0:5^l>=K}, A0=ceil[r(r+2l5)/2], U=ceil sqrt(A0). Since log_5 2<1/2 and log_5 K<=l5, A<=A0 and sqrt(A)<=U. Young's inequality (U+3/2)sqrt(e)<=10e/21+(21/40)(U+3/2)^2 yields the closed cap

    e < (441/1600)(2U+3)^2 + (21/10) B.                  (E1)

A tighter exact integer cap E(K,b) is the largest n>=0 satisfying

    40n-42B<=0, or (40n-42B)^2 < 441(2U+3)^2 n
                     with 40n-42B>0.                     (E2)

This is precisely 20n/21 < (U+3/2)sqrt(n)+B for n>0. After dividing by n its right side decreases, so binary search or an exact quadratic formula gives the largest such n; the search is finite by E1. `core.py` computes it. Example caps for b=2,b=4: K=50000 ->88,92; K=10^6 ->155,158; K=10^8 ->214,217; K=10^12 ->396,400; K=10^20 ->752,756; K=10^50 ->3367,3371; K=10^100 ->10675,10679. The earlier e<M5 cap did not give such bounds of logarithmic size. The larger examples are upper bounds, not assertions that such solutions exist. No upper bound on a, X, or root heights is assumed in M1.

## 4. M2: growth necessity for the entire even-e branch

Put K=M5, L=ln K. The ith smallest ordinary prime excluding 2,5 is at least 3i: except for 3 these primes lie in residues 1,5 modulo 6 and begin at 7. Thus K>=3^r r!, r<=L. For r>=1, summing the log of the factors or integrating ln t gives L>r ln r (using ln3>1). For L>=16 this implies r<2L/ln L: otherwise r ln r>=L because ln(2L/ln L)>(ln L)/2. Consequently A<=1.5 L^2 for all L and A<3 L^2/ln L when L>=16. B<=7+2L follows from ell(K)<=2L+1 and H0<=6,W0<=1. Inequality Q implies

    (20/21)e < sqrt(e A)+(3/2)sqrt(e)+7+2L.              (G)

For e>=16^4=65536, if L<e^(1/4), the RHS divided by e is at most sqrt(1.5)/16+1.5/256+7/65536+2/4096 <20/21. Hence L>=e^(1/4)>=16, so A<12 L^2/ln e. If L<(1/4)sqrt(e ln e), RHS/e is strictly below sqrt(12)/4+1.5/256+7/65536+(1/2)e^(-1/4) < 7/8+3/512+7/65536+1/32 <20/21 (using ln e<=sqrt(e)). Contradiction. Therefore every actual even-e solution in this domain satisfies

    ln M5 >= (1/4) sqrt(e ln e),     e>=65536.            (G1)

In particular e=O((ln M5)^2/ln ln M5) as M5 grows; it also follows directly from E1 and the factorial estimate for r. If M5<=e^C for fixed C>0, then e>=65536 would imply e<=16 C^2 ln e and hence e<=256 C^4. Thus e<=max(65535, floor(256 C^4)) in this polynomial-growth class. This is a new absolute bound within a stated class, not a universal upper bound for M5 or H2. Every unbounded-even-e sequence must violate any polynomial direct-child growth bound. Unlike the previous odd-e X/e->1 implication, no assumption on the transfer X/e is made in G1.

## 5. M/C3: complete even-e exclusion M5<=10^8

Assume the original H2 e>=41, b=2 or4 and gcd(v,105)=1; these gcd conditions follow from the given e%(2d) exclusions (d=6,10,14 or12,20,28). No other exponent exclusion is needed in this certificate. K=10^8 gives E(K,2)=214, E(K,4)=217. Since 16w^2<7e, and the complete wheel's allowed w<=9 are 4 and 6, possible mixed-leaf labels are 1249 and 31249. Their exact orders of 5 are 624 and 1736, respectively (direct modular orbit checked). No e<=217 has 5^e=-1 modulo either label. Thus s_L=W_L=0 in these classes. In T this removes both terms, giving the exact no-leaf bound

    e < sqrt(e A0)+B0/2, B0=2W0+H0+2+r+ell(K).            (NL)

The integer maximum is obtained from 2n<=B0 or (2n-B0)^2<4 A0 n when 2n>B0; Young gives e<A0+B0 as a finite scan cap. K=10^8 yields e<=146 (b=2), e<=149 (b=4). Every admissible odd part v is prime: it is at least 11 and less than 121, with gcd(v,105)=1. Hence there are exactly 21 exponents to check:

    b=2: 46,58,62,74,82,86,94,106,118,122,134,142,146;
    b=4: 44,52,68,76,92,116,124,148.

For each fixed exponent put Q=(5^e+1)/(5^b+1), product of all nonbase true roots. Every such actual root has exact order 2e for 5, because v is prime and smaller odd order part would duplicate an ordinary prime in the base source. Thus e divides (p-1)/2, i.e. e divides 5^w J-1 for p=2*5^w J-1. All roots internal since no mixed leaf; J>1. The algorithm does NOT require candidate labels to be prime or their children to satisfy all closure constraints, so it is a safe relaxation.

At any stage let R be remaining root product and B_rem the remaining multiplicative child budget. If R>1 and m is the minimum actual remaining w, then R=(-1)^s mod 5^m (s remaining root count); hence

    m <= max(v5(R-1),v5(R+1)).                            (P)

Both valuations are finite because R>1. Enumerate all w between previous w and this bound (also 5^(w^2)<(2K)^e, a proved necessary bound); enumerate all J<=B_rem satisfying J=5^-w mod e, J odd and five-free, J>1. Require p>=2e+1, increasing lexicographic (w,p), p|R. Recurse with R/p and floor(B_rem/J). Lexicographic order chooses one canonical order of actual roots. For an actual completion its next minimum root occurs among the candidates by (P), the order condition, the charge bound, and the multiplicative budget. Induction on the remaining number of roots proves coverage. Every recursion strictly decreases R; all branches finite. A surviving terminal R=1 would only be a relaxed candidate, not a full solution. No terminal survives in these 21 cases.

Primary `close_even.py` performed all 21 searches (54 states, 118 w-cases, 97,301,314 J-cases, 33 retained divisors, zero completed products). Separate runs for K=10^6 (12 exponent cases) and 10^7 (14) also close; their classes are included in the K=10^8 proof. Independent `independent.py` does not import the primary solver, checks all even small leaf exponents by exact trial division rather than the wheel, computes the caps by scanning the Young bounds, and enumerates p=1+2e*k with CRT k=-e^-1 mod 5^w (rather than J progressions). It does not use the individual w square-root bound within the high search. It agrees on all 21 rows, 54 states and 33 retained divisors; 97,301,269 CRT candidates, zero terminals. Thus **M5>100000000 for every even-e original H2 solution**. No search limit on a, depth, number of descendant vertices, or unknown root magnitudes was imposed. The absolute cap on e comes from M1, not from arbitrary exponent truncation. No assertion that this proof covers M5>10^8.

## 6. M4: new two-source bound on a, and odd-e ratio consequence

For even a, true ordinary binary roots have h=1 (their order of 2 is divisible by 4). A leaf root must be p=2*5^w-1, w positive even, so its count n2 satisfies W3 with total charge <=X. Internal true roots number <=r(M2). From the below-root identity in section 1, the below-root h sum H_B2<log_2(2M2). Thus the exact dyadic budget gives

    a = Y + n2 + s_I2 + H_B2,
    a < alpha X + 2 + sqrt(5X/12) + r(M2) + log_2(2M2).  (A1)

The logarithmic bound for B2 applies to arbitrary descendants. In odd e, 3 is a five-source root and a cannot be odd; hence F(B2)<3/2 and every ordinary child of D2 is at least 7 (3 and 5 unavailable). Consequently r(M2) may be replaced by the smaller r_*(M2) based on primes 1 mod6; in particular r_*(M2)<=log_7 M2. Since log_2(7)>2 and log_2(3/2)<1, (A1) gives for odd e

    a < alpha X + 3 + sqrt(5X/12) + (3/2)log_2 M2.       (A2)

If a is odd, the earlier supplementary quadratic reciprocity law for 2 gives h<=2 for true binary roots: h>=3 would imply p=7 mod8, 2 is a square and p-1 has dyadic valuation1, contradicting even order. There is at most one pure leaf (3), and for mixed leaves h=1,2 imply w even,odd respectively, except that p=3 is already the pure leaf. Distinct mixed leaf labels therefore have distinct positive w. Their number is <=sqrt(2X), by the sum of distinct positive integers. The same removal identity yields

    a < alpha X + 2 + 2sqrt(2X) + 2r(M2) + log_2(2M2).   (A3)

The latter coarse inequality also upper-bounds A1. In the even-e case with M5<=K, substitute X<=e<=E(K,b) into A1 or A3: these are explicit simultaneous a,e bounds of order (ln K)^2/ln ln K + ln M2, with no a parity assumption needed for the coarser version. For example bounded M5 and subexponential M2 in a imply bounded a. This latter finiteness was already available by earlier direct-child estimates; the new contribution is the substantially stronger e dependence and the coefficient alpha of X in A1/A2.

For odd e, combine the preceding report's proven `ln M5=o(sqrt(e ln e)) => X/e ->1` with A2 and a>=Y>alpha X-1. In any sequence e->infinity, if ln M5=o(sqrt(e ln e)) and ln M2=o(e), it follows that **a/e -> log_2 5**. The even-e branch cannot have an unbounded subsequence under the first condition by G1. Quantitative positive-deviation consequence of A2: for 0<eps<=1 and e>=max((4/eps)^2,12/eps), a>=(alpha+eps)e implies log_2 M2>eps*e/3. Proof: the constant 3 and sqrt(5e/12) are each <=eps*e/4; use X<=e and rearrange A2. For negative deviation a<=(alpha-eps)e, Y<alpha X and a>=Y give e-X>(eps e-1)/alpha, hence >=eps e/6 for e>=2/eps and alpha<3. The earlier effective transfer converse then forces ln M5 >=(eps/72)sqrt(e ln e) for sufficiently large explicit e (use delta=eps/6 in the preceding report's threshold). These are restrictions on any divergent sequence, not contradictions. There is no proof that the ratio limit is impossible.

For completeness the wheel also strengthens the prior odd-e fixed-M5 transfer inequality. W4, W_I<=sqrt(e A) using r_*(K), and the logarithmic below-root charge bound W_B<log_5(3K/2) from the prior report give e-X < e/21+(sqrt(A)+4/3)sqrt(e)+log_5(3K/2). Solving the quadratic in sqrt(e) or taking the minimum with the previous bound provides a further explicit e cap given X,K. This does not give an absolute cap for unrestricted odd e.

## 7. Executed verification, reproduction, and status

`audit.py`: validates all 15 filter primes/residues, all 720721 prefix inequalities, 144123 partial minimal-leaf-count sums, periodic extension coefficients, exact integer caps for 11 K values and both b, exact small leaf orders, three known positive balances (a,e)=(2,1),(6,1),(18,4), all outside H2's e>=41. `close_even.py` K=10^6,10^7,10^8 runs; `independent.py` K=10^8,b=2 and b=4 complete independent runs. Every execution passed. Exact arithmetic only, no probable-prime acceptance. The primary and independent search counts are recorded in JSONL, with every exponent and its terminal status. Finite computations are used only with the proven analytic caps and complete coverage arguments. The shell driver reproduces canonical outputs and SHA256. No Lean or lake executable available in this environment; zero new kernel-accepted declarations, no axiom audit, no official submission or assignment changes. The original H2 is still open. Neither M2 nor M5 is shown uniformly bounded. Odd-e low-order large-prime alphabet, unrestricted X and binary forest height remain open. Previous X33/39/45/51 branches not newly closed except insofar as they satisfy M5<=10^8 in the even-e domain.

References: [original H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2); [previous weighted root-charge and transfer bounds](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/root-charge-budget-20261203/README.md); [mixed-root square-root bound](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/mixed-leaf-bound-20261203/README.md); [shared ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md). The new argument is elementary, using the inherited exact forest identities, multiplicative orders, ordinary inequalities and exact finite arithmetic. No new invocation of transcendence theorems.
