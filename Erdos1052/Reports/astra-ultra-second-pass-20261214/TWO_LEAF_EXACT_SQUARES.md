# An exact-square mass obstruction for two ordinary leaves

2026-12-14 JST. Paper argument + exact rational certificate. No bound is assumed on exponents, the number of repeated bases, the number of ordinary primes, or the size of the unitary perfect number. Not an unrestricted solution of [Erdős #1052](https://lefttosolve.com/p/Erdos1052.erdos_1052).

## Theorem

Write $f_q=v_q(n)$, $a=f_2$. The ordinary primes $P$ are the odd primes with $f_q=1$; $L$ counts $p\in P$ for which no member of $P$ divides $p+1$. Let $n$ be any unitary perfect number with $L\le2$ other than $6,60,90,87360$. Define

$$
 G=\{q\ge11:\ q\text{ prime},\ f_q=2,\ q\equiv\pm1\pmod5,\ q\not\equiv\pm5\pmod{13}\},
 \quad w=[f_{11}=4],\quad v=[f_{37}=3].
$$

The following assertions hold **simultaneously**.

1. **Mass:** $M=\sum_{q\in G}q^{-2}+w/11^4+v/37^3>1/9500$. In particular $G$ is nonempty, and putting $z=\min G$ gives
   $$\sum_{q\in G}q^{-2}>1/58100,\qquad |G|>z^2/58100.$$
2. **Location:** $z\le2741$ (162 eligible primes). More precisely, for $(w,v)=(0,0),(0,1),(1,0),(1,1)$ respectively, $z$ is at most **521, 659, 1381, 2741**. Thus the entire class with no odd prime of exact exponent 2 has no further solution under $L\le2$. The square base is necessarily distinct from the exceptional exponent base in the [31-prime obstruction](../astra-ultra-integrated-20261214/TWO_LEAF_13_BRANCH.md).
3. **Twenty-prime alternative:** either $q^2\parallel n$ for at least one of
   $$11,19,29,31,41,59,61,71,79,89,101,131,139,149,179,181,191,199,211,241,$$
   or the **first seven ordinary primes** are exactly one of the following two prefixes:

   | Prefix | Additional necessary condition |
   |---|---|
   | $3,5,7,13,79,631,883$ | $f_{17}>0,\ 4\mid f_{17}$ |
   | $3,5,7,13,103,229,823$ | $f_{23}>0,\ 4\mid f_{23}$ |

   In the absence of a square in the list, $4\mid a$ and $|G|\ge2$. More generally, outside both prefixes, if $f_{31}\ne2$ then $M>1/2900$.

## Prior reduction

By [Global two-leaf classification, A and B](../astra-ultra-integrated-20261214/GLOBAL_TWO_LEAVES.md), an unknown example as above has at least three distinct repeated odd prime bases, $a$ even and ordinary primes through 19 exactly $3,5,7,13$ or $3,5,7,19$. In the [19 branch](../astra-ultra-integrated-20261214/TWO_LEAF_19_BRANCH.md) the unrestricted part of the theorem gives $f_{11}=2$, so all statements follow directly ($11\in G$). We use **no** restriction on the 31 exponents from the previous work.

It remains to prove the two bounds for $M$ in the 13 branch. The identity $\prod_{q\mid n}(q^{f_q}+1)=2n$ supplies each ordinary prime once with multiplicity. The ordinary primes 3 and 7 are already supplied by $5+1$ and $13+1$, and they are themselves the two leaves. Each later ordinary prime is $1\bmod3$ and must have an ordinary child among the smaller primes.

## Charging only the eligible squares

Suppose $M\le1/K$, where $K=9500$ for the full case, or $K=2900$ when both prefixes are excluded and $f_{31}\ne2$. Other than eligible squares, an exact odd square $q^2$ must supply 5 or 13 through $q^2+1$: these are precisely the roots $\pm2\bmod5$ and $\pm5\bmod13$. Put $i,j\in\{0,1\}$ according as 5, respectively 13, is supplied by an exact square. There is at most one square supplying each. The smallest possible 5-supplier is 17 (3,7,13 are ordinary); for 13 the minimum is 31, or 47 when $f_{31}\ne2$ (5 is ordinary). A single square supplying both may safely be overcounted. Thus all exact odd squares and the two singled-out powers $11^4,37^3$ together have abundance product at most

$$
 (1-m)^{-1},\qquad m=\frac1K+\frac{i}{17^2}+\frac{j}{s^2},
 \quad s=31\ (K=9500),\quad s=47\ (K=2900).
$$

Indeed $\prod(1+x)\le1/(1-\sum x)$ for nonnegative $x$ with sum below one. Importantly, we reserve 5 and/or 13 as already supplied whenever the corresponding flag is one. This removes paths that would otherwise count their contribution twice.

## Exact prefix certificate and unbounded tails

Let $B=2^{20}$. For an increasing ordinary prefix $O$ starting at $3,5,7,13$, let $A$ be the already supplied ordinary primes (including reservations). Put $D=\sum_{p\in O}v_2(p+1)$ and $F=\prod_{p\in O}(1+1/p)$. Since there are at least three repeated odd bases, $a\ge D+2$. Round $D+2$ up to an even $a_0$, or to a multiple of four if $5\in A$ (then $a\equiv2\bmod4$ would supply 5 again via $2^a+1$).

For each odd prime $q\le B$ outside the starting four, find the least $d=3,\ldots,7$ excluding $(q,d)=(11,4),(37,3)$ for which $q^d+1$ is coprime to every member of $A\cap\{3,5,7,13\}$; put $d=8$ if none passes. Every remaining repeated component at this base has exponent at least $d$. Include $1+q^{-d}$ even for absent or already accounted bases; this only increases the upper bound. For larger bases bound the remaining reciprocal mass by $\sum_{k>B} k^{-3}\le1/(2B^2)$. Consequently an upper bound $U$ for the whole repeated product is obtained by multiplying the small-prime factors by $(1-m)^{-1}(1-1/(2B^2))^{-1}$. The script rounds the partial product not including $(1-m)^{-1}$ upward after each multiplication to the next $10^{-14}$ and finally to the next $10^{-10}$, with integer arithmetic.

The ordinary vertices split into two paths by selecting one ordinary child per nonleaf; a child cannot be used twice. Read upwards, $p'-1\ge2(p-1)$, so vertices $\ge x$ on a path have abundance product at most $(x+1)/(x-1)$ by telescoping. Thus any next ordinary prime $\ge x$, as well as stopping, requires

$$
 \frac{2^{a_0+1}}{2^{a_0}+1}
 \le F U\left(\frac{x+1}{x-1}\right)^2.
$$

Reject $F\ge2$ and, in the second case only, the two excluded prefixes. At every other node the script verifies failure at $x=B$, ruling out stopping or a larger next prime. Enumerate all next primes $p$ up to $B$ in increasing order, breaking on failure at $x=p$ by monotonicity. Require $p\equiv1\bmod3$ and a nonempty set of ordinary children in $O$, each supplied once and none already supplied. All possible children are smaller than $p$. These are the only tests. The certificate closes with the following node counts:

| $K$ | $(i,j)=(0,0)$ | $(1,0)$ | $(0,1)$ | $(1,1)$ |
|---|---:|---:|---:|---:|
| 9500 | 69 | 3 | 8 | 1 |
| 2900 | 76 | 3 | 7 | 1 |

This proves the mass inequalities. The cutoff bounds the certificate, not $n$ or its prime factors.

## Converting mass to explicit witnesses

For $q>B$, eligible primes lie in the classes $1,9\bmod10$. In either progression starting at $t>B$, the sum of inverse squares is at most $\int_{-1}^\infty(t+10x)^{-2}dx=1/(10(t-10))$. Use $1/(5(B-10))$ for both classes together. For each listed $T$ add the reciprocal squares of all eligible residue primes $T<q\le B$ with each summand rounded upward to the next $10^{-17}$. The certificate checks that this bound plus $w/11^4+v/37^3$ is below $1/K$ in each entry. Hence $z\le T$.

| $(w,v)$ | $T$ for $K=9500$ | $T$ for $K=2900$ |
|---|---:|---:|
| $(0,0)$ | 521 | 181 |
| $(0,1)$ | 659 | 191 |
| $(1,0)$ | 1381 | 211 |
| $(1,1)$ | 2741 | 241 |

There are 19 eligible residue primes through 241; adding 31 gives the stated list. If none is an exact square, $z>241$ and $|G|>z^2/58100>1$. In the first exceptional prefix $79+1$ supplies 5 and $883+1=4\cdot13\cdot17$ forces 17 into the support. In the second $229+1=2\cdot5\cdot23$ supplies 5 and forces 23. Neither 17 nor 23 can have odd exponent since 3 is already supplied; exponent $2\bmod4$ would supply 5 again. This proves all claims.

The certificate uses only the Python standard library. The two prefixes are **necessary alternatives**, not examples. Exact squares satisfying the restrictions are not generally excluded, and $L\ge3$ is not addressed. No formal checker, submission or novelty claim.

