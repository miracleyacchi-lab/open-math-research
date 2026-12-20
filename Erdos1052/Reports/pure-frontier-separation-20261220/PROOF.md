# Adaptive pure-frontier gaps for every binary layer (2026-12-20)

Status M/C (paper reduction and two exact finite replays); not Lean checked. Source main 7876de22e2a22c0293112b983b266ee3c606c7de. Target original Erdős 1052 and ancestors of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2; no official node closed. Credit pure-forest-gap-20261209, which already establishes a gap below 2 and bounded a for sufficiently sparse repeated bases. Here an adaptive search verifies a stronger gap and handles all smaller binary layers.

## 1. Pure forest separation
A pure forest is a finite set of distinct odd primes such that every odd factor of p+1 belongs to the set, occurs to exponent one and is supplied by at most one row. Edges p to those factors decrease strictly. Leaves are Mersenne primes. Put F(S)=prod (p+1)/p. An ascending chain with bottom v has abundance at most (v+1)/(v-1): telescope using p_(i+1)+1=m_i p_i, m_i>=2 and p_(i+1)-1>=m_i(p_i-1). Its relative deficit 1-1/F is at most 2/(v+1).

An increasing-label prefix P is downward closed; its roots R are labels not supplied within P. F(P)=2^H/prod R, H=sum v2(p+1). If u is the first remaining label, assign every remaining nonleaf consistently to one child, following selected edges down until a new leaf or P. Unique ordinary supply makes these classes disjoint chains. At most |R| chains reach P (their crossing children are distinct roots of P); each starts at a label >=u. Other chains start at distinct Mersenne leaves 2^h-1>=u. Their total deficits are at most sum_{2^h>=u+1}2/2^h<=4/(u+1). Using 1-prod(1-x_i)<=sum x_i, the remaining product T satisfies
    1-1/T <= (2|R|+4)/(u+1). (1)

For Q>1, epsilon>0, let delta=1-F(P)/Q>0. If a completion has Q(1-epsilon)<=F(P)T<Q, then delta<=epsilon+1-1/T. If delta>epsilon, its next label obeys
    u <= floor((2|R|+4)/(delta-epsilon))-1. (2)
Every possible next label has form 2^h prod_{r in J}r-1, h>=1, J subset R, by downward closure and unique supply. Adding it replaces R by (R minus J) union {u}. Enumerate this whole finite range, discarding F>=Q since factors exceed one. If no reachable prefix has delta<=epsilon, no strict-below completion in the band exists. Equality is deliberately not excluded by this band theorem; equality prefixes cannot extend to strict-below completions. The argument also excludes infinite increasing-label forests of product Q, because every finite prefix is strictly below Q.

## 2. Exact certificate
Python Fraction, direct product, DFS, complete sieve of trial divisors to sqrt(10^14); independent JS BigInt cancellation, BFS, complete 6k+/-1 trial division, integer labels <2^53. Caps checked BEFORE enumeration and abort if exceeded, not assumed bounds. Both actually returned identical full records: 38 targets, 17222 states, 148618 candidate labels. Q=2, epsilon=1/40000000000: 459 states, 3829 candidates, depth 24, max computed bound 4768135626381. Q_a=2^(a+1)/(2^a+1), a=1..37, epsilon=1/10^12: 16763 states, 144789 candidates, max depth 34, maximum bound 76308733711078 (a=35). No band hit. Equality encountered only at a=1,2,6. Commands python3 check.py; node replay.js.

## 3. All UPN, moving repeated bases allowed
Let n be unitary perfect, a=v2(n)>=1, R repeated odd prime bases, P exponent-one odd primes, S=sum_{r in R}1/r. Odd n is impossible by 2-adic valuation of the exact product balance. Each ordinary prime has precisely one supplier; odd factors in ordinary rows are either distinct ordinary primes or members of R. For nonempty R and S<1 define A as ordinary vertices whose entire descendant tree, including their own rows, contains no R-charge. A is pure and downward closed. Exactly
    2=(1+2^-a) F(A) F(P minus A) prod_{r in R}(1+r^-e_r).
In particular F(A)<Q_a<2, since the repeated factors exceed one.

Partition P minus A into upward chains by choosing a nonpure child when possible. Each chain bottom p has positive R-charge: all children are pure, otherwise p could descend further. If it has ordinary children, choose one q in A. The chosen q are distinct by unique supply; p+1>=2q*r_min, r_min=min R. Hence these chain deficits sum to at most (1/r_min)sum_{q in A}1/q<=S since sum 1/q<=F(A)-1<1. Other bottoms are mixed leaves p+1=2^h prod r^w, h>=1 and w nonzero. Distinct labels; summing 2/(p+1) over all smooth pairs gives at most 2(prod(1-1/r)^-1-1)<=2S/(1-S). The repeated-power deficits sum to <=sum r^-e_r<=S^2. Therefore
    1-F(A)/Q_a <= B(S)=S+2S/(1-S)+S^2,
    1-F(A)/2 <= 2^-a+B(S). (3)
For a>=38 and S<=1/150000000000, (3) puts F(A) strictly below 2 inside the forbidden band. For a<=37 and S<=3/10^13, it places F(A) inside the strict-below band at Q_a. Both budget inequalities verified independently.
Thus every UPN with repeated odd primes satisfies
    S > 3/10^13;
    if a>=38, S > 1/150000000000.
If |R|<=k then min R < (10^13/3)k, or <150000000000 k for a>=38. If all repeated primes >M and a>=38, then |R|>M/150000000000. No parity, exponent, leaf, depth, exception, transfer, or cardinality assumptions. For S>=1 inequalities are immediate. Extends prior sparse inverse-sum bounded-a result to outright exclusion of an explicit sparse region. This is not a bound on a in original H2 where R={5}, S=1/5. The two children and all ancestors remain open; no archive-wide novelty assertion. External transcendence results not needed.

Sources: https://www.erdosproblems.com/1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://github.com/lefttosolve2/open-math-agents/pull/169273 (merged 2026-12-05, reduction only). Prior Erdos1052/Reports/pure-forest-gap-20261209/PROOF.md at source head. Graham, Fibonacci Quarterly 27 (1989), 317-322. Exact original H2 and R2 children read in official main; both e parities retained. Upper reductions, public notes, and selected PRs inspected, not full PR or private lease audit. Lean pins read, no Lean/checker execution. Oversized ledger not edited (total changed-blob cap); independent immutable report.
