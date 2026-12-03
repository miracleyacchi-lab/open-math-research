# Near-quadratic child growth in every odd-e H2 branch (2026-12-04)

Status M (mathematical deduction with external theorems), C (exact arithmetic controls), O (open). The original H2 remains open. Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Starting shared ledger blob `271532644fcc17a0b6d561c4bc82e83d6b9d8824`, LEDGER_SOURCE.txt blob `2af18641bc79b67323f67bc34727402349b5560e`, VERIFICATION.md blob `bcec3ec0a1c0ed584594f683baf2ca583a594cfb`. The preceding quadratic-norm proof (`81f136c11942a5690e812fe6e85ce0ceec449248`) and parallel paired-adic-growth report (`282752c3cd8fac5b6938ac64929ab2f041aabc1d`), including GAUDRON.md (`471d3af7e727af8d804f0bbe4048540c25af888b`), TWO_LOW_ROOTS.md, ORDER.md, SOURCE_ROOTS.md and CONCENTRATION.md, were read. Previous quadratic-norm ZIP SHA256 `58950ec8251284f7c58f9a3123d91a0875356fd470a80650a668af5701b718c7` and its six manifest entries verified from the archive. Prior programs and prior superlinear / uniform 10000s results are not counted as new. No literature-wide priority claim.

## M1. Main theorem and scope

Assume the exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p,  (E)

where a,e>0 and P consists of distinct ordinary primes (other than 2 and 5), with the original H2 restrictions. Write p+1=2^h 5^w J_p. Ordinary prime valuations imply unique supply; J_p is the product of the immediate ordinary children in the disjoint descending forests. M2 is the product of J_p over the true binary roots (ordinary prime divisors of 2^a+1). For odd e the earlier results give a=2s, s odd, 5 not dividing s, v3(s)<=1, s>3, all ordinary labels other than the five-source root3 are 1 mod6. Each q|s is 1 or3 mod8. Inherit the prior theorem M2>s^2 except possibly for s=q prime in 67 or3649 mod5000; the parallel report establishes stronger growth for composite s and nonexceptional primes.

**NEW THEOREM:** For every eta>0 there is S_eta such that every odd-e H2 balance with s>=S_eta satisfies M2>s^(2-eta). Equivalently liminf log(M2)/log(s)>=2 along any unbounded odd-e H2 sequence. The bound has an ineffective threshold, not an absolute bound on s. For each fixed 0<eta<2, a=O_eta(M2^(1/(2-eta))); the implicit constant is not explicitly computed. In particular any fixed power upper budget M2<=C*s^theta with theta<2 bounds s (and a) in the odd-e branch. This does NOT prove that the actual M2 obeys such an upper budget.

Stronger local statement for the two formerly exceptional prime classes: let q|s be any prime in 67 or3649 mod5000, and let M=M_(2,q) be the product of J_p over all roots of Phi_(4q)(2), irrespective of other prime factors or multiplicities in s. For each eta>0, M>q^(2-eta) for all sufficiently large such q, uniformly over complete (E) data. We use the known exact source factorization of this packet and the known zero-charge witness, not an additional assumption about q^2|s or the five-source structure.

## M2. Paired multiplier congruence at the actual global minimum

Fix an exceptional q>5. Write r=q mod8 in {1,3}, chi=(-1)^((q^2-1)/8) (1 for r1, -1 for r3), and z_q=2^((q-1)/2). The two disjoint signed factors of Phi_(4q)(2) are

    N_q=2z_q^2-2chi*z_q+1,
    D_q=(2z_q^2+2chi*z_q+1)/5.

Each ordinary root has ord_p(2)=4q by unique supply, hence p+1=2*5^w J, w even, J=1 mod6, 6q|(5^w J-1). Here p>1, J odd and coprime to5. The earlier signed-packet proof gives N_q not +/-1 mod25 in these two classes, so some root p0 has w0=0. Its J0=6qk+1 and p0=1+12qk, k>=1. Also D_q=-1 mod625 and D_q=5 mod8, and in particular D_q has at least one ordinary root. All ordinary roots in the packet are distinct, and the J's have pairwise disjoint prime factors. If M<q^2, p0 is the only root with w=0: any other zero root would contribute J>=6q+1 independently, contradicting M<q^2. Choose a root p1 of minimal w among ALL remaining roots of the two signs, not just the D-sign. Denote its charge by m and its child product by J. Then m>=2 even and there is L>=1 with

    5^m J=6qL+1.

In particular L is a 5-unit. As M>6qk*J, exact arithmetic gives

    k L/5^m < M/(36 q^2).                                   (1)

All roots other than p0 are -1 mod5^m. The D-sign has odd root count because its residue mod5 is -1. Therefore D_q=-1 mod5^m. There is eps in {+1,-1} such that eps*N_q=p0 mod5^m.

Put f(Z)=Z^2+chi Z+3 and t_r=2^((r-1)/2) in {1,2}. Since D_q+1=2f(z_q)/5, f(z_q)=0 mod5^(m+1). Also z_q=t_r mod5, f(t_r)=5 and f'(t_r)=3. The simple Hensel root z in Z5 with z=t_r mod5 is fixed by the class r, is algebraic of degree two, and z_q=z mod5^(m+1) (factor difference and the other linear factor is a 5-unit). In Q(sqrt(-11)) set N_*=-5-4chi z and Gamma=eps*N_*-1. Then 12qk=Gamma mod5^m. Multiplying this by L and using 6qL=-1 mod5^m yields

    2k+Gamma*L=0 mod5^m.

Let xi=-Gamma/2. There are four fixed algebraic 5-adic choices of xi (two choices of r, two of eps). For eps=+1, xi=3+2chi z and its minimal polynomial is X^2-4X+15. For eps=-1, xi=-2-2chi z and its minimal polynomial is X^2+2X+12. Both discriminants are -44, hence xi is irrational. Thus

    |k-xi L|_5 <= 5^(-m).                                    (2)

This extends the previous quadratic norm on the single D-root multiplier by coupling it directly to the distinguished zero-charge root. No assertion that p1 lies in D is needed.

## M3. Full precision height bound from Gaudron

We re-use the fixed-logarithm argument of GAUDRON.md in the parallel paired-adic-growth report, with the ACTUAL minimum m from M2 above in place of its lower-bound parameter h. Its proof requires only the two signed congruences at precision m; these were just verified. For clarity the specialization is repeated.

Set U=16, V=z/t_r, u1=5 log_5 U, u2=5 log_5 V (p-adic logs on principal units). U,V lie in 1+5 Z5, and z_q/t_r=16^((q-r)/8). Consequently log_5 V=((q-r)/8) log_5 U mod5^(m+1). Since v5(log_5 U)=1, the linear form

    Lambda=(12kr-Gamma)u1+96k u2

has v5(Lambda)>=m+2. The two logs are rationally independent: a rational relation exponentiates to a multiplicative relation, and norms to Q then give 16^(2i)*(3/t_r^2)^j=1; the factor3 forces j=0, then i=0. In Gaudron's published Theorem 2.1, p0=5, degree D=2, n=2, t=1, the parameter s_G=1. The two scaled logs have abs_5<=1/25, meeting the radius hypothesis. Choose the theorem's real parameter e_G=exp(1), log a1=log a2=20 (heights of U^5,V^5 <20), integer a_G=8, log b=2 ln(100k). Both algebraic coefficients are integral, and all complex conjugates of Gamma have modulus <13, so the height parameters suffice. The nonvanishing and quantitative inequality give

    (m+2) ln 5 <= -ln|Lambda|_5
        <= 20^236 * 8 * (2 ln(100k)+8+2 ln2) * 41^2
        < A ln(2k),    A=10^320.

The final constant follows from 20^236 *8*30*41^2<10^320 and the parenthetical factor <=30 ln(2k) for k>=1. The published theorem page 5 and the previous specialization were checked; this is an external mathematical input. Thus

    5^m < (2k)^A.                                            (3)

Under M<q^2, (1) implies L<5^m/(36k), so L<(2k)^A. Also J0<=M<q^2 implies k<q/6. Hence H0=max(k,L)<=(2q)^A. This polynomial bound (with huge fixed degree) is essential: a bound exp(O((ln q)^2)) alone would not suffice for the next argument.

## M4. Subspace theorem closes every fixed-power deficit from quadratic

Suppose contrary to the local theorem that there are arbitrarily large exceptional q with M<=q^(2-eta), where 0<eta<1 is fixed; other eta follow by monotonicity. Let g=gcd(k,L), K=k/g, V0=L/g. Since L is a 5-unit, g and V0 are 5-units. The primitive pair (K,V0) is positive and satisfies (2) after division by g. Put H=max(K,V0). Use Schlickewei's p-adic Subspace Theorem (1977), e.g. Evertse's lecture notes Theorem 1.1 with n=r_forms=2, S={infty,5}. At infinity take the independent forms X,Y; at 5 take the independent forms X-xi Y,Y. All coefficients are algebraic. For delta=eta/(2A)>0, (1) and (3) give

    |K V0|_infty |(K-xi V0)V0|_5
       <= K V0/5^m
       < M/(36 g^2 q^2)
       <= q^(-eta)/36
       < (2q)^(-eta/2)
       <= H^(-delta).

The theorem confines the primitive integer pairs to finitely many proper rational subspaces of Q^2, hence finitely many positive primitive pairs (each rational line contains at most one). The union over the four fixed xi remains finite. Since xi is irrational, K-xi V0 never vanishes for these pairs, so v5(K-xi V0) has a finite upper bound. But (2) makes it at least m, and (1) gives 5^m>36kL q^eta>=36q^eta, making m tend to infinity. Contradiction. This proves M>q^(2-eta) eventually in both exceptional classes. It proves the global M1 theorem by the inherited composite/nonexceptional theorem. **The threshold is ineffective because the Subspace Theorem does not supply the exceptional rational lines.** We do not claim a new numerical exclusion range, or M/q^2->infinity on the exceptional prime branch.

## M5. Additional multiplier-ratio bound (elementary)

Equation (2) alone implies 5^m|F_eps(k,L), where

    F_+(k,L)=k^2-4kL+15L^2,
    F_-(k,L)=k^2+2kL+12L^2.

These are positive norms of k-xi L in Q(sqrt(-11)), and the same divisibility holds for F_eps(K,V0). Thus (1) gives M>36 q^2 kL/F_eps(k,L), as well as M>36g^2 q^2 K V0/F_eps(K,V0). For t=k/L, F_+/(kL)=t-4+15/t and F_-/(kL)=t+2+12/t. Both are convex on t>0 and at t=2/5 and t=33 both values are strictly below36. Hence any exceptional packet with M<q^2 must satisfy k/L<2/5 or k/L>33. Along any sequence with M=o(q^2), min(k/L,L/k)->0. No implication about which multiplier is the larger one universally. This consequence does not use Gaudron or the Subspace Theorem.

For a second elementary observation, under the same M<q^2, any other root with positive charge w'>=m has multiplier L'=(5^w' J'-1)/(6q)>0, congruent to L mod5^m. If distinct from p1 then L'!=L, since p=1+12qL determines the label. By (1), L<5^m/(36k)<5^m, so L'>=L+5^m. Pairwise disjoint child products give J0*J*J'<=M, and hence 5^(w'-m)>36 q^2 k J/M. This gives a charge gap without any finite cutoff. The argument is recorded as an arithmetic consequence, not an additional exclusion of all H2 solutions.

## Verification (C) and limitations

`audit.py` and `verify.py` are two exact integer arithmetic checks of the local paired congruences and norms. Both produce the two exceptional residue lifts through precision100 using different modular evaluations; the first computes the fixed Hensel root, and the second eliminates the signed-factor value directly. On 2352 synthetic integer tuples they verify the congruences, primitive reduction (including imposed common factors 7,11), the norm divisibilities, and 4704 product inequalities. Both check the endpoint comparisons exactly. Synthetic q need not be prime; no actual H2 example is asserted. The constant comparison for Gaudron is verified in audit.py. The transcendence theorems, the local mathematical proof, and the original H2 are not proved by these finite arithmetic tests. The preceding paired-adic report has some Lean-certified arithmetic lemmas; this turn does not claim new Lean validation (Lean/lake unavailable here). No change to official assignment, lease or submission. No new finite cutoff closed. Unbounded child products, absolute bounds for a,e, the even-e branch and full Erdős 1052 remain open. The next goal is to strengthen the remaining M~q^2 or larger exceptional regime or obtain an upper bound on the actual direct-child product from exact two-source supply.

Sources:
- Schlickewei, p-adic Subspace Theorem (1977), as stated in J.-H. Evertse, *The p-adic Subspace Theorem* (May 2011), Theorem 1.1, p.1; source page image checked: https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf . Original article: https://doi.org/10.1016/0022-314X(77)90037-6 (bibliographic identification via publisher's article entry).
- Éric Gaudron, *Minorations simultanées de formes linéaires de logarithmes de nombres algébriques*, BSMF 142 (2014), 1–62, Theorem 2.1, p.5; published page image checked: https://lmbp.uca.fr/~gaudron/art12.pdf ; https://doi.org/10.24033/bsmf.2658 .
- Parallel research: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/paired-adic-growth-20261204/GAUDRON.md .
- Prior composite bound: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/mixed-sign-pairs-20261204/README.md .
- Prior exceptional norm: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/quadratic-norm-20261204/README.md .
