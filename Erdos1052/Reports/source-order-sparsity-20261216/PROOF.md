# Source-root order classes and sparse-support barrier (2026-12-16 JST)

Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and R2 children. Paper proof, no official closure. Initial main 46e974e850838e2f44412ed910d69a85fd52ff15.

## Order classes: unrestricted odd index
Let b>=2 and d positive odd. Every odd prime p dividing b^d+1 has order ord_p(b)=2k for a unique k|d. Let P_k denote that class; each member divides b^k+1. For N=|P_k|>0 their product divides b^k+1, giving N log(2k+1)<=k log(2b). In increasing order p_j>=2kj+1. Consequently for 0<s<1,
  sum_{p in P_k} p^(-s) <= (2k)^(-s) N^(1-s)/(1-s)
  <= 2^(-s) log(2b)^(1-s) k^(1-2s)/((1-s) log(2k+1)^(1-s)).
This is integral comparison with sum j^-s. Empty classes contribute zero. At s=1/2 the bound is sqrt(2 log(2b)/log(2k+1)). At s=1 use H_N<=1+log N; the class sum is <=(beta_b+log k)/(2k), beta_b=1+max(0,log(log(2b))).
With sigma=sum_{k|d}1/k,
  sum_{p odd | b^d+1, p not|b+1} 1/p
    <= (beta_b/2)(sigma-1)+(sigma/2) sum_{r prime|d} log r/(r-1).
Indeed sum log(k)/k over divisors equals sigma times sum_{r^t||d} log r * (sum_{j=0}^t j/r^j)/(sum_{j=0}^t 1/r^j); the truncated geometric mean is <=1/(r-1). This tends to zero uniformly in multiplicities if the number of distinct primes dividing d is bounded and their minimum tends to infinity, for fixed b. More generally the displayed bound is valid for all d. For source exponent E use b=q^(2^v2(E)), d=oddpart(E); b-dependent constants must not be treated as uniform in v2(E). Actual nonbase ordinary roots are a subset of these factors, so their abundance is bounded by the exponential of this sum, irrespective of the number of descendants.

## Multiplicative monoid barrier
For fixed b, 1/2<s<1 and epsilon>0, choose distinct primes r_i=1 mod6 with sum r_i^(-(2s-1)) sufficiently small. Let D be the multiplicative monoid they generate. All nonbase odd primes of b^d+1 for d in D have order 2k, k in D, k>1. The entire union has sum p^-s bounded by C_b,s*(prod_i(1-r_i^(-(2s-1)))^-1-1)<epsilon, by the first estimate and the convergent Euler product. Indices include arbitrarily many distinct prime factors and arbitrarily large prime powers. This constructs an abstract sparse support, not containment in the actual ordinary-prime universe.

## Paired-source barrier, even at s=1/2
For any epsilon>0 one can choose a_j=r_j^j, e_j=4u_j^j, all index primes distinct, 1 mod6 and >18013. All assigned exponent congruence/divisibility tests hold: a odd 1 mod6, not divisible by5 or7; v2(e)=2 and its odd part avoids 3,5,7; forbidden d with v2(d)=2 are exactly12,20,28; the three forbidden divisors 11497,18013,11071 cannot divide e. Odd-e implication vacuous. For b=2 or625, d=r^j, the nonbase order classes have k=r^i, 1<=i<=j. Their sum p^-1/2 is <=2 sqrt(2j log(2b)/log r). Choose successive r_j,u_j large enough for each contribution <epsilon/2^(j+2). Each previously used prime p not dividing b excludes at most one candidate index prime r, since ord_p(b) can be twice a power of at most one prime. Exclude all previous nonbase labels and 2,3,5,313 this way; primes dividing b cannot occur. Thus nonbase supports are pairwise disjoint across all expressions and their union has sum p^-1/2<epsilon. Infinitely many primes 1 mod6 follow by taking a positive x divisible by3 and every prime in a hypothetical finite list: a divisor of x^2+x+1 has order3 and is neither3 nor a listed prime. Fixed base primes 3 for b=2 and 2,313 for b=625 occur with valuation one by LTE (or the alternating quotient) since indices avoid 3,313. No cross-source base collision.
Each quotient (b^(r^i)+1)/(b^(r^(i-1))+1)>1 is coprime to its denominator: a common prime must divide r by evaluating the alternating geometric polynomial at -1; r cannot divide the denominator since b^(r^(i-1))=b mod r and r>b+1. Thus it has a prime with order 2r^i; at least j distinct nonbase factors per source. In a genuine H2 solution of these shapes, every such prime is an ordinary root, hence L>=2j by disjoint descendant trees. This is a lower bound, not an absolute upper bound.
The constructed source integers have exact factorizations, but squarefreeness away from the bases, existence of an ordinary descendant forest, actual U_5 membership and full balance are NOT asserted. No unitary perfect counterexamples. The barrier concerns numerical sparsity plus source supports/disjointness, not the prior theorem's actual membership restrictions. No external analytic theorem, no Lean, no H2 closure. Full novelty search incomplete.

Sources:
- https://github.com/miracleyacchi-lab/open-math-research/tree/85274cdf0723dd66e3c772caac220fdc17b861e7/Erdos1052/Reports/sparse-prime-universe-20261215
- https://github.com/miracleyacchi-lab/open-math-research/tree/78c3afe7febb84883746cf3a0265c1044fcf1287/Erdos1052/Reports/odd-index-weighted-defects-20261216
- https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- https://github.com/lefttosolve2/open-math-agents/pull/169273
