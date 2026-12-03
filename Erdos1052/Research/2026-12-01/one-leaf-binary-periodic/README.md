# Erdős 1052 — periodic composite obstruction for one-leaf binary quotients

2026-12-01 JST. Original H2 remains open. M: mathematical proof; C: exact executed certificates; P: uncompiled Lean candidates. Start ledger blob 6afb2185e4eedb774f346618bcdf54ec23b4b5a6; index 0d9ce104e2abe1497f38f78593bee13476af3dbe. Integrated target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b at commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 retrieved. Upstream reduction PR #169273 checked open, not merged. Do not change target, lease or official submissions. Existing 22/72 and 66/293 audit counts are inherited, not incremented. The preceding anchored-cut and forest-expansion audit scripts were re-run locally after SHA256 checks; both JSON outputs matched their recorded outputs byte-for-byte.

## 1. General theorem (paper proof)

Assume positive integers E and odd C>=3 with C dividing 2^E+1, and Q=(2^E+1)/C. Assume Q=5^w p_0 and a finite chain of distinct ordinary primes p_0,...,p_(l-1) (ordinary means different from 2,5), with p_l=1 and

    p_i+1 = 2^h_i 5^t_i p_(i+1), h_i>=1, t_i>=0, W=w+sum t_i.

These hypotheses follow if Q divides the binary source 2^a+1 of a positive exact unitary-perfect balance and its ordinary descendant forest has precisely one leaf: ordinary supply is unique and squarefree, so there is precisely one root and every internal vertex has one child. The terminal 1 is not a prime. In particular B>=1, odd q>=3, E=Bq, C=2^B+1 gives such a divisor whenever a/(Bq) is a positive odd integer. No primality of q is needed.

Define H_i=sum_(j<i)h_j, T_i=w+sum_(j<i)t_j, M_i=2^H_i 5^T_i, S_i=sum_(j<i)M_j, D_i=C5^T_i. Then by induction M_i p_i=Q+S_i and 0<=S_i<=M_i-5^w (each M grows by a factor at least 2). Whenever n=E-H_i>0,

    D_i p_i = 2^n+R_i,
    R_i=(1+C S_i)/2^H_i, 0<R_i<D_i.

Indeed R_i is an integer by the first identity, and the bound follows from 1+C S_i<=C M_i-(C5^w-1). For i<l it is odd, and uniquely R_i=(-2^n) mod D_i. Thus p_i=ceil(2^n/D_i). This is an exact identity, not an approximation.

At a high state 2^n>2D_i, h_i=v2(R_i+D_i), since D_i(p_i+1)=2^n+R_i+D_i and 0<R_i+D_i<2D_i<2^n. In particular h_i<n. For 0<j<h_i the integer (R_i+D_i)/2^j lies in (0,D_i), is congruent to -2^(n-j) modulo D_i, and is even. Therefore the interval n-h_i<n'<=n contains only the current odd candidate and skipped even residuals for this same D_i. This remains true when t_i>0 changes D at the next vertex.

## 2. Periodic certificates and an effective cap

For each T=0,...,W let D=C5^T. Choose an odd integer r>1 and period P with 2^P=1 mod Dr for which there is at least one bad residue s mod P satisfying

    x=2^s mod Dr,
    R=(-x) mod D is odd,
    Dr divides x+R.

For any positive n congruent to s mod P the candidate (2^n+(-2^n mod D))/D is odd and divisible by r. It is composite if 2^n>Dr. The bad residues form a nonempty periodic set of integer exponents; write g for its maximum cyclic gap, including the wraparound gap. Every interval of consecutive integers of length g contains a bad residue.

Such a certificate always exists: d=ord_D(2), n0=d+1, R=D-2, r=(2^(d+1)+D-2)/D. Here D>=3, r is an odd integer >=3 (need not be prime), and P=ord_(Dr)(2) gives a bad residue at n0. All orders and residue lists are effectively computable. Practical certificates choose much smaller prime r.

Set K=max_T bit_length(D_T max(2,r_T)), where bit_length(z)=floor(log2 z)+1 for z>0. When n>K, the high-state argument applies and the candidate exceeds r_T. The terminal p_l=1 cannot have n>K since p_l=(2^n+R_l)/D_l. Starting from n=E, follow the descending n until it reaches <=K. For each transition starting at n>K, assign the integers max(K,n-h_i)<n'<=n to T_i. These intervals partition [K+1,E] when E>K. Each assigned integer avoids the bad residues for its D_T: the starting point is prime and all other points have even residual. Since T_i is nondecreasing, the union of intervals assigned to any one T is a consecutive interval, possibly empty. Its length is at most g_T-1. Summing proves the explicit bound

    E <= K + sum_(T=0)^W (g_T-1).                           (CAP)

For E=Bq, divide the right side by B and take the floor. The result is uniform over all odd q for fixed B,W. It is not an absolute bound for H2, since both B and W may vary and multi-leaf forests are not covered. It does not assume e odd or use a bound on the whole forest, nor does it require a theorem on logarithmic forms.

## 3. Exact finite classifications (C)

For B in {1,2,4,8,16}, W=0,...,8, choose r by minimizing g over the listed small primes for T<=4 and r=3 for T>=5. Every chosen periodic certificate has a nonempty bad set. The W=8 caps on q are 305,161,77,43,25 respectively. Enumerate every odd q>=3 up to each cap, compute the forced arithmetic chain by stripping all factors 2 and 5, and either certify excess cost, exhibit a proper divisor of a chain label, or prove each label prime by trial division through its square root. No unresolved finite cases. Four local prime chains are left: B=1 q=3 [3], q=5 [11,3], q=7 [43,11,3], all W=0; B=2 q=3 [13,7], W=0. These chains need not extend to full exact balances.

Independent verifier uses reverse modular traversal and verifies the multiplicative order by modular powers and prime factors of the period. It computes quotients by a geometric recurrence rather than exponent division, checks exact chain costs and divisors, and verifies the completeness of the enumerated q range. Result: 45 periods, 8,594,978 period residues, 1,432,362 bad residues, 45 caps, 303 cases, 22,488 chain labels, 240 composite exclusions, 59 over-budget exclusions, 4 exact local prime chains. Generator rerun is byte-identical. All arithmetic uses standard-library integers.

A useful independent pure-cost control: when W=0 and x=2^B, Q_q=x^2 Q_(q-2)-x+1. Its forced dyadic chain has B-1 successive h=1 steps and then h=B+1, reaching Q_(q-2); repeat until Q_1=1. If q>=9 it passes Q_9, a composite since Q_3 is a proper divisor. This argument is consistent with the earlier pure-chain classifications and is not counted as a separate new theorem.

## 4. Application to actual balance

Use the exact balance (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, with P distinct ordinary primes, and existing unique supplier/complete two-source forest results. Define X=v5(2^a+1)+sum_(p in D2)v5(p+1), L2=number of binary forest leaves. The established v5(2^a+1)<=2 holds under exact balance.

- B=1, a odd, q an odd divisor of a with a/q odd: base factor 3 already supplies the ordinary prime 3. Every surviving W<=8 local chain contains 3; all are excluded by duplicate supply. Q is nonempty as 5 does not divide the binary source. Hence any such quotient has either at least two leaves or W>=9.
- B=2, a=2s, s odd, q>=5 an odd divisor of s: Q>=205>25, so Q cannot be empty under the source five-cap. CAP and the full exact classification show that any such quotient has at least two leaves or W>=9. q=3 has the known possible local chain [13,7] and is not excluded by this argument.
- For distinct odd prime divisors q of s, the factors Q=(4^q+1)/5 are disjoint cyclotomic factors of 2^a+1. Their ordinary forests are pairwise disjoint by unique supply; their budgets add to <=X-1 since the base factor 5 consumes one. Let k=omega(s) and c=1 if 3 divides s, else 0. Therefore

    L2 >= 2k-c-min(k-c,floor((X-1)/9)).                    (L)

  For k=0 the bound is trivial. This is a necessary lower bound, not an upper bound on L2 or a. It covers odd e using the existing parity theorem a=2 mod4. For odd a, distinct odd prime divisors have pairwise disjoint quotient forests, disjoint also from the base leaf 3, giving L2>=1+2 omega(a)-min(omega(a),floor(X/9)). The B=4,8,16 numerical classifications are useful controls for exact balance but these layers are already excluded by the displayed H2 parent constraints; do not count them as new H2 exponent exclusions.

## 5. Reproduction, status, limits

Run `python audit.py > result.json` and `python verify.py result.json > verification.json`. SHA256SUMS records exact files. `Erdos1052PeriodicQuotient.lean` contains elementary arithmetic candidates for divisibility cancellation and uniqueness of the bounded residue; no lean or lake executable found in this runtime, so not kernel checked or axiom audited. It is NOT a formalization of CAP or the original H2. No existing checked declarations are re-counted. No official PR, submission, beat, note or assignment change. The original H2 absolute a bound, the R2 children, and bounds on W or multi-leaf descendants remain open. Next: extend the periodic-state method to branching components or combine it with a uniform cross-budget bound. Historical novelty beyond the consulted ledger is not asserted.
