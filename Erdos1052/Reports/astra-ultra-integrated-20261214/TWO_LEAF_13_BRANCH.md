# Thirty-one possible exponent witnesses for at most two ordinary leaves

2026-12-14 JST. Mathematical argument plus exact integer/rational verification, not Lean-checked. This note completes the **restricted exponent** classification by handling the 13 branch. Not a solution of the unrestricted [Erdős #1052](https://lefttosolve.com/p/Erdos1052.erdos_1052).

## Theorem

Let $f_q=v_q(n)$, $P$ be the exponent-one odd prime divisors, $R$ the number of odd prime bases with $f_q\ge2$, and $L$ the number of $p\in P$ with no $q\in P$ dividing $p+1$. Define

$$
 \begin{aligned}
 W=\{&11,17,19,23,29,31,37,41,43,53,59,61,67,73,113,137,\\
 &181,197,211,401,421,523,773,1229,1409,1741,1861,2633,\\
 &16381,585889,1515541\}.
 \end{aligned}
$$

**Every unitary perfect number with $L\le2$ other than $6,60,90,87360$ has a base $q\in W$ with either $4\mid f_q>0$ or $f_q\ge5$ and $\gcd(f_q,6)=1$.** Equivalently, if each $q\in W$ with $f_q\ge2$ has $f_q\equiv2\pmod4$ or $f_q\equiv3\pmod6$, then the four displayed examples are the complete list under $L\le2$. There is no bound on $R$, the number of ordinary primes, the sizes of the exponents, or any exponent outside $W$.

Assume these local restrictions. [The prior global two-leaf analysis](GLOBAL_TWO_LEAVES.md), Theorems A and B, reduces any other solution to $R\ge3$ and $P\cap[3,19]=\{3,5,7,p_*\}$ with $p_*\in\{13,19\}$. The companion 19-branch proof excludes $p_*=19$ under our restrictions: all its witness primes belong to $W$. We now treat $p_*=13$.

## Forced exclusions

Use the product identity $\prod_{q\mid n}(q^{f_q}+1)=2n$. Every odd prime in a numerator divides $n$; each ordinary prime has exactly one occurrence with multiplicity. Here 3,7 are supplied by $5+1,13+1$, respectively. Thus $a=f_2$ is even. The two leaves are 3 and 7. No further ordinary vertex can lack an ordinary child.

Each present $q\in W$ has one of three possible **types** $d=1,2,3$: ordinary, repeated with exponent $2\bmod4$, or repeated with exponent $3\bmod6$, respectively. In each case $q^d+1$ divides $q^{f_q}+1$ because $f_q/d$ is odd. In particular a prime $q\in W$ with $q\equiv2\bmod3$, if present, must have type 2. Those also congruent to $\pm2\bmod5$ then supply 5; **two distinct such primes cannot coexist**.

We show the primes $11,17,19,23,29,31,37,41,43$ are absent. Arrows marked by $d$ below denote divisibility of $q^d+1$ by the indicated prime(s), not equality.

1. Presence of 11 forces $11\xrightarrow{2}61$. Prime 61 cannot be ordinary: its only possible child 31 is not ordinary since $31+1=32$. Type 3 of 61 supplies 7 again. Thus $61\xrightarrow{2}1861$; odd type at 1861 supplies 7. Then $1861\xrightarrow{2}1229,1409$, and $1229\xrightarrow{2}773$, $1409\xrightarrow{2}2633$. Both 773 and 2633 must supply 5, impossible.
2. Odd type at 43 forces 11, and its type 2 supplies $5^2$. Prime 37 cannot be ordinary since $37+1=2\cdot19$ and 19 is not ordinary by the branch assumption. Type 3 forces 43; type 2 supplies 5 and forces 137 which also supplies 5. Thus 43 and 37 are absent. Now 31 is not ordinary, its type 3 supplies 7, and its type 2 forces 37.
3. Prime 211 cannot be ordinary since $211+1=4\cdot53$ and 53 cannot be ordinary. Its type 2 forces 113 and 197, both supplying 5. Type 3 forces 53 and 73. Prime 53 supplies 5. Prime 73 cannot be ordinary since $73+1=2\cdot37$; type 3 supplies 7, and type 2 supplies 5 again. Thus 211 is absent.
4. Odd type at 421 forces 211. Its type 2 forces 17 and 401; the latter has type 2 and forces 53. Both 17 and 53 supply 5. Hence 421 is absent. Now 29 forces 421, while 17 and 41 each force 29. Prime 23 supplies 5 and forces 53, which supplies 5 a second time.
5. Prime 19 cannot be ordinary by hypothesis and type 3 supplies 7. Thus $19\xrightarrow{2}181$ and, since odd type there supplies 7, $181\xrightarrow{2}16381$. Prime 16381 cannot be ordinary: $16381+1=2\cdot8191$ and $8191+1=2^{13}$. Type 3 forces 37. Type 2 forces 585889; odd type there forces 41, and type 2 forces 37. This excludes 19.

The accompanying script checks primality by trial division and the needed numerical divisibilities directly.

## Two exhaustive prefix certificates

Use $B=65536$. For a prefix $O$ of $P$ let $D=\sum_{p\in O}v_2(p+1)$, $F=\prod_{p\in O}(1+1/p)$ and $a_0$ be the least even integer $\ge D+2$. As $R\ge3$, $a\ge a_0$. For a bound $U$ on the abundance product of all repeated odd bases, a continuation with next ordinary prime at least $x$ (or no continuation) requires

$$
 \frac{2^{a_0+1}}{2^{a_0}+1}\le F\,U\left(\frac{x+1}{x-1}\right)^2 .
$$

Indeed each nonleaf selects a smaller ordinary child and no two can select the same child. The two paths thus obtained grow by $p'-1\ge2(p-1)$, giving the telescoping bound in [the global analysis](GLOBAL_TWO_LEAVES.md), §2.

For $U$ start with $(B+1)/B$, bounding all repeated bases above $B$ by $\prod_{j>B}(1-j^{-2})^{-1}$. For each nonexcluded odd prime $q\le B$ outside the fixed starting prefix, multiply by $1+q^{-d}$ for the least remaining possible repeated type $d=2,3$, or 1 if neither is possible and $q\in W$. For $q\notin W$ we test the exact exponents 2 and 3 only: if both fail, **include $1+q^{-4}$** to cover every larger exponent without any restriction. A type that supplies an already supplied member of $\{3,5,7,13\}$ is impossible. This is an upper bound because $f_q\ge d$ and additional ordinary bases may be overcounted. After each multiplication round upward to the next $10^{-14}$ and finally to the next $10^{-8}$ by integer arithmetic.

At each prefix discard $F\ge2$; otherwise check that the displayed inequality fails at $x=B$, excluding stopping and all next primes above $B$. Enumerate possible next primes $p$ up to $B$; once the inequality fails at $x=p$, all larger candidates are excluded. Reject forbidden primes and those forcing a forbidden prime by $p+1$. Require $p\equiv1\bmod3$ and a nonempty set of children in $O$, none supplied before or with multiplicity greater than one. All ordinary children are smaller, so these requirements are necessary.

**First pass.** Start at $3,5,7,13$, excluding the nine primes above. Stop a branch successfully if its first six ordinary primes are $3,5,7,13,79,631$. The exact enumeration visits 48 nodes; all other branches close. Thus these six form the required prefix.

**Second pass.** Now 5 and 79 are supplied by $79+1$ and $631+1$. In addition to the nine excluded primes we may exclude 1515541: odd type supplies 7, and type 2 forces 113, which would supply 5 again. Initialize the forbidden set with these ten exclusions. For any $p$ outside the six fixed primes reject a type $d$ if $p^d+1$ is divisible by a forbidden prime, a member of $\{3,5,7,79\}$, or the square of one of the six. Scan all odd primes $\le B$ in increasing order; a possible ordinary prime outside the six must exceed 631, pass its type-1 test, and have a possible smaller ordinary child. Insert $p$ into the forbidden set only when all three conditions hold: $p\in W$, it cannot be ordinary, and both repeated types fail. Outside $W$, an ordinary prime can be ruled out as ordinary but never excluded entirely by that test. Repeat until unchanged. This is sound by induction on each exclusion and on the increasing order for possible ordinary children. There are only finitely many additions. The resulting forbidden set has 28 elements (counting 1515541), and the possible ordinary set up to $B$ has 103 elements including the six. Apply all these type rejections also to the repeated-product bound and restart at the six-prime prefix. All 10 nodes close.

The bound $B$ is only a certificate cutoff; the path and repeated tails are included. This proves the theorem. All positive claims are restricted to the stated hypotheses. Further progress still requires eliminating the exceptional exponent witnesses in general, and treating more than two leaves. No 3-Higgs assumption, external computational classification, formal submission or novelty claim is made.

