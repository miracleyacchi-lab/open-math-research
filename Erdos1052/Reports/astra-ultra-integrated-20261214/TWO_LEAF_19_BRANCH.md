# Two ordinary leaves: a forced square and a short obstruction in the 19 branch

2026-12-14 JST. Paper proof with exact rational certificate; not a proof of Erdős #1052 or its H2 target.

## Statement

Write a unitary perfect number as $n=2^a\prod_{q\ \mathrm{odd}}q^{f_q}$; here $f_q=v_q(n)$, zero for a missing prime. Let $P$ consist of odd primes with $f_q=1$, $R$ count the odd prime bases with $f_q\ge2$, and $L$ count $p\in P$ for which no member of $P$ divides $p+1$.

Suppose $L\le2$, $R\ge3$, and $P\cap[3,19]=\{3,5,7,19\}$. Then

1. **$37\in P$, $f_{11}=2$, $f_{61}\ge2$.**
2. **At least one of the following holds:**
   - $4\mid f_q$ for a present $q\in\{61,1861,1229,773,523\}$;
   - $f_q\ge5$ and $\gcd(f_q,6)=1$ for a $q\in\{61,523\}$.

In particular the entire 19 branch is excluded when every odd repeated exponent is either $2\bmod4$ or $3\bmod6$. This imposes no magnitude or cardinality bound. Only the displayed small list of bases needs the indicated restrictions. No hypothesis on the size of $n,a$ or the number of ordinary primes.

The prior same-day global classification (Theorems A and B) gives the 13/19 dichotomy, independently of this proof. The path decomposition is also credited to [two-complex-rays](https://github.com/miracleyacchi-lab/open-math-research/blob/843befeb2/Erdos1052/Reports/two-complex-rays-20261214/PROOF.md). The argument here proves a conditional branch implication directly, without using the earlier search outputs.

## 1. Tail bounds and exact pruning

Let $F(O)=\prod_{p\in O}(1+1/p)$. Unitary perfection is equivalent to

$$
 F(P)\prod_{f_q\ge2,\ q\ \mathrm{odd}}(1+q^{-f_q})
 =T_a=\frac{2^{a+1}}{2^a+1},\qquad \sum_{q\ \mathrm{odd},\, f_q>0} v_2(q^{f_q}+1)=a+1.
$$

An ordinary prime has exactly one occurrence across all numerator factors. Here 3 is supplied by $5+1$, 5 by $19+1$, so $a$ is even and cannot be $2\bmod4$. Thus $4\mid a$. Every other ordinary prime above 19 is $1\bmod3$. Both leaves are already used by 3 and 7. An ordinary prime in $(19,37)$ would have to be $1\bmod3$; 31 is the only such prime and $31+1$ has no odd factor. Hence 37, if ordinary, is next after 19.

For each nonleaf choose one ordinary child dividing $p+1$. Distinct vertices cannot choose a common child by the unit valuation. Reversing the chosen edges partitions $P$ into two increasing paths, each step $p'=mp-1$ with even $m\ge2$. On any such path the successive vertices starting at a vertex at least $x>1$ satisfy $p_j\ge1+2^j(x-1)$. Their abundance product is at most $(x+1)/(x-1)$ by telescoping; both paths together contribute at most its square. This applies at every cutoff, with no path-length bound.

Take an increasing initial segment $O$ of ordinary primes containing the prescribed prefix, and let $U_0$ be those $q\in O\cap\{3,5,7,19,37\}$ already supplied by $p+1,\ p\in O$. If $q$ is a repeated odd base, $q^{f_q}+1$ is coprime to $\prod U_0$. Put $B=16384$. For every odd prime $q\le B$ outside the mandatory prefix, let $d_q$ be the first $f\in[2,9]$ satisfying this coprimality, or 10 if none. In the test excluding $f_{11}=2$ start at 4 for $q=11$, since $3\mid11^3+1$. This gives a lower bound on every possible repeated exponent; absent bases cause no problem. In both tests we may overcount selected ordinary bases beyond the mandatory prefix. Thus the repeated product is at most

$$
 U=\frac{B+1}{B}\prod_{q\le B\ \mathrm{odd\ prime},\ q\ \mathrm{outside\ prefix}}(1+q^{-d_q}),
$$

using $\prod_{k>B}(1-k^{-2})^{-1}=(B+1)/B$. The script rounds $U$ **up** to the next $10^{-8}$ using integer arithmetic.

If $D=\sum_{p\in O} v_2(p+1)$ then $a\ge D+2$ since $R\ge3$. Let $a_0$ round $D+2$ up to a multiple of four. If the next ordinary prime is at least $x$ (also if there is none), necessarily

$$
 T_{a_0}\le F(O)\,U\left(\frac{x+1}{x-1}\right)^2.
$$

First exclude $F(O)\ge2$. At each remaining prefix the last inequality fails for $x=B$, ruling out both stopping and a next prime above $B$. Try all primes above the current prefix up to $B$ in order, breaking when the inequality fails by monotonicity. Require each candidate to supply a nonempty set of already present ordinary primes, each exactly once and not supplied previously. This condition is necessary since the odd prime divisors of $p+1$ are smaller than $p$, and there is no third leaf. These are all the pruning rules.

The accompanying exact script closes **3 nodes** with 37 forbidden as an ordinary prime, starting at $(3,5,7,19)$, and **28 nodes** with $f_{11}=2$ excluded starting at $(3,5,7,19,37)$. Hence $37\in P$ and $11^2\parallel n$. Now $61\mid11^2+1$; 61 cannot be ordinary since its sole potential ordinary child 31 would itself be a third leaf. Thus $f_{61}\ge2$.

## 2. Forced exponents without size restrictions

Whenever $d\mid f_p$ with odd quotient, $p^d+1\mid p^{f_p}+1$. All odd prime divisors of the latter are in the support of $n$. Neither 3 nor 5 can be supplied again.

* If $4\mid f_{61}$ we are done. If $f_{61}\equiv2\bmod4$, then $1861\mid61^2+1$. Its exponent cannot be odd since $7^2\mid1861+1$ whereas $f_7=1$. Unless its exponent is divisible by four, $1229\mid1861^2+1$ forces the latter prime into the support. Its exponent is even since $3\mid1229+1$. Unless divisible by four, this forces $773\mid1229^2+1$. Finally $3\mid773+1$ and $5\mid773^2+1$ force $4\mid f_{773}$.
* Suppose $f_{61}$ is odd. If not divisible by three, it is already at least five and coprime to six. Otherwise $7\cdot523\mid61^3+1$. An odd $f_{523}$ divisible by three would supply 7 a second time, since $7\mid523^3+1$. The case $f_{523}=1$ is impossible: $523+1=4\cdot131$, and 131 cannot be ordinary since $3\mid131+1$; hence 523 would be a third leaf. Finally $5\mid523^2+1$ excludes $f_{523}\equiv2\bmod4$. This proves the alternatives.

## Scope and replay

The exact script uses only Python standard-library integers and fractions. The restriction to $B$ is on a **certificate** with uniform tail proof, not a bound imposed on $n$ or its factors. No Lean or official checker verification is asserted. The unrestricted exponent alternatives, the 13 branch, and more than two ordinary leaves remain open here.

External context: [Left to Solve](https://lefttosolve.com/p/Erdos1052.erdos_1052), [Maciejewski, revised treatment](https://certxiv.org/abs/certxiv%3A2611.00005). In particular no 3-Higgs or external bounded-box assumption is used.

