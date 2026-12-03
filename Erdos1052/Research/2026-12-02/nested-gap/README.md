# Erdős 1052 — exponential separation of simultaneously nested solutions

2026-12-02 JST. M = mathematical proof using a stated external theorem, C = exact verified arithmetic certificates, O = open. **No unconditional absolute upper bound on a is proved.** The start-of-turn shared index request returned HTTP 429. The latest ledger/index and concurrent novelty could not be confirmed; no further API requests were made after 429. The previous locally preserved matched-transfer report was read in full, and all eight SHA256SUMS entries verified. Earlier confirmed index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and ledger blob 712acf203d3d0911fb9752bed7880e770dab355e are not asserted current. Pinned H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. No change to official submission, lease, assignment, beat or note.

## 1. Exact two-source comparison

Let (a_i,e_i,P_i), i=1,2, be two actual original H2 solutions, so

    (2^a_i+1)(5^e_i+1) product_{p in P_i}(p+1)
      = 2^(a_i+1) 5^e_i product_{p in P_i}p.

Ordinary primes P_i are distinct and exclude 2,5. Write D2_i,D5_i for the complete downward closures of the respective sources. The known transfer identities are

    T(X_i)=(1+2^-a_i) F(D2_i)=5^X_i / 2^Y_i,
    2/T(X_i)=(1+5^-e_i) F(D5_i),
    Y_i=floor(X_i log2 5), Y_i<=a_i, X_i<=e_i,

where F(S)=product_(p in S)(1+1/p). Suppose a1|a2 and e1|e2 with both quotients odd, and e2>e1. Then the source divisibilities imply D2_1 subset D2_2 and D5_1 subset D5_2, because the actual closures are deterministic. The preceding matched_transfer_20261202 theorem (Section 3) proves that every five-source packet contributes strictly positive net transfer. Therefore e2>e1 gives X2>X1. In particular a2>a1, because a fixed binary source determines X uniquely. This uses the prior theorem, not a new proof of it.

Put x=X2-X1>=1, y=Y2-Y1 and lambda=5^x/2^y. Since 2<alpha=log2 5<3, the floor differences give 2x<=y<=3x. Inclusion and the exact identities imply

    (1+2^-a2)/(1+2^-a1) <= lambda <= (1+5^-e1)/(1+5^-e2).       (1)

Unique factorization gives lambda!=1. Thus

    lambda<1 => 0<1-lambda<2^-a1,
    lambda>1 => 0<lambda-1<5^-e1.                             (2)

These are inequalities for actual solutions, not scalar surrogate packets. No a,e,X, root or vertex bound is assumed. In particular this treats changing X, unlike the previous fixed-transfer odd-divisibility rigidity result.

## 2. Unconditional exponential gap for nested solution pairs (M)

Use Matveev's theorem in the real multiplicative form (as stated in Altassan and Luca, *On the equation sum_{j=1}^k jF_j^p=F_n^q*, Journal of Number Theory, DOI 10.1016/j.jnt.2020.05.005, Theorem 2.1). For the nonzero expression lambda-1, take t=2, gamma=(5,2), exponents (x,-y), field Q (D=1), A_1=2, A_2=1, B=3x. The log heights of 5,2 are ln 5<2, ln 2<1; both coefficients nonzero. The theorem yields

    |lambda-1| > exp[-1.4 * 30^5 * 2^4.5 * 2 * (1+ln(3x))]
               > exp[-2^31*(1+ln(3x))],

since sqrt(2)<3/2 and (336/5)*30^5<2^31. Combine with (2) to obtain the sign-specific bounds

    lambda<1 => x > exp(a1 ln2 / 2^31 - 1)/3,
    lambda>1 => x > exp(e1 ln5 / 2^31 - 1)/3.

In particular x > exp(min(a1 ln2,e1 ln5)/2^31 - 1)/3. Also a1>=Y1> X1 log2 5 -1, e1>=X1, so

    x > exp((X1 ln5 - ln2)/2^31 - 1)/3.

This prohibits bounded-relative-growth nested chains with e increasing and a,e tending to infinity. More precisely, any such chain must have exponential-in-X jumps in the transfer between steps with strict e increase. If e is eventually fixed, the prior fixed-X pair theorem rules out an infinite strict odd-divisibility chain. We do NOT claim that every divergent sequence has a nested subsequence: large mutually incomparable exponent primes defeat that inference. Fast-growing nested chains also have not been excluded.

## 3. Exact finite certificate method for the all-exponent ratio gaps (M/C)

For a proposed upper ratio R>=1 (an integer), let m=a1, base=2 on the branch lambda<1, or m=e1, base=5 on lambda>1. If respectively a2/a1<=R or e2/e1<=R, then x<=R*m (x<=X2<=e2 and x<=X2<=a2). Equations (2) and Matveev give

    m < 2^32 * (1+log2(3 R m)).

Indeed ln2>1/2, ln5>1, ln(3Rm)<=log2(3Rm). Let s=ceil(log2(3R)), U=2^40(s+1). At m=U the reverse strict inequality holds, since U/2^32=256(s+1) > 1+s+40+log2(s+1). For m>=U the reverse inequality persists: log2(m/U)<=2(m/U-1), and U/2^32>2. Hence m<U. It is safe to retain the integer upper U.

Given m<=U, put N=R U. Choose coprime p,q with q>N and a certified rational interval L<alpha<H, and let E=max(|qL-p|,|qH-p|). If N E<1 then for all integers 1<=x<=N, y arbitrary, q does not divide x, so |px-qy|>=1 and

    |x alpha-y| >= (1-N E)/q.

This is a determinant bound on the whole range, not enumeration of possible exponents. The generator finds p/q by continued fractions of the rational midpoint; the checker verifies only the above exact conditions, not reliance on convergent optimality. Since lambda=exp((x alpha-y)ln2), the mean-value theorem gives

    lambda>1: |lambda-1| >= ln2 * |x alpha-y|,
    lambda<1: |lambda-1| >= ln2/(1+2^-a_min) * |x alpha-y|,

using (1) and a1>=a_min. The prior transfer20_b4 result gives X>=21 and hence a>=Y>=48 (checked 2^48<5^21<2^49). We use a_min=48, and original e_min=41. Let g be the corresponding rational lower bound with ln2 replaced by its certified lower endpoint. Then (2) implies g < base^-m. If g*base^(V+1)>=1, all m>=V+1 are impossible, so update U to min(U,V). Iterate; any U below the relevant minimum certifies exclusion for every exponent, without a finite exponent-search assumption. The logarithm boxes are obtained via the convergent atanh series: ln t=2 sum_{k>=0} z^(2k+1)/(2k+1), z=(t-1)/(t+1), with explicit rational geometric tail upper bound.

Main certificates (R, branch, sequence of reduced U):

    R=10^12, lambda<1: 86,48,47 (contradiction to a1>=48).
    R=10^26, lambda>1: 58,40 (contradiction to e1>=41).

Consequently for EVERY simultaneously nested actual H2 pair with e2>e1,

    lambda<1 => a2/a1 > 10^12,
    lambda>1 => e2/e1 > 10^26.

Thus no proper matched cut with e decreased can have both odd quotients <=10^12, anywhere in the original H2 exponent range. The two sign branches have different bounds, not simultaneous lower bounds on both quotients. These thresholds are certified choices and not optimality claims. The argument only compares genuine nested solutions. It gives no upper bound on the index of the first solution nor the indices of arbitrary incomparable solutions. No new all-H2 branch is claimed closed.

## 4. Reproducibility and open status

Run `bash RUN.sh` in this report directory (Python 3.10+, standard library). audit.py used 350 terms with z=1/3 and 2/3; verify.py independently used 200 terms with z=1/3 and 1/9 and ln5=2ln2+ln(5/4), with a weaker geometric tail. Independent checker verifies gcd(p,q)=1, q>N, N E<1, initial cap, each updated cap and both headline exclusions. 34 ratio/sign cases and 73 exact stages verified. Both scripts rerun byte-identically. The 21 marked excluded cases overlap by design, not 21 distinct original H2 cases. No Lean/lake present in runtime; no kernel acceptance or axiom audit. The proof uses Matveev as an external paper theorem. The source inclusion and positivity steps depend on the previous exact balance and matched-transfer proof. X>=21 is an earlier result, not re-established in this report.

Sources: original pinned H2 https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean ; earlier X>=21 report https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-shared-ledger/diagnostics/erdos1052-research/reports/transfer20_b4_20261202/README.md ; local matched_transfer_20261202/README.md ; Altassan & Luca, Theorem 2.1, https://doi.org/10.1016/j.jnt.2020.05.005 . Original public problem remains open https://www.erdosproblems.com/1052 .

O: Unconditional absolute upper bound still unproved. This spacing theorem does not establish existence of a proper matched cut or comparability of arbitrary solutions. In particular the fixed-X antichain and unbounded-X incomparable branches remain, as do sufficiently fast nested chains. Continue on actual prime support/unique supply rather than treating the new spacing constants as completion of H2.
