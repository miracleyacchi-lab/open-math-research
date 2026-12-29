# Paths of odd components and a product bound on repeated exponents

This note concerns positive integers satisfying $\sigma^*(n)=2n$. All statements are necessary conditions. The estimates do not imply a uniform upper bound on $K$.

## Definitions

Write $n=2^a\prod_{q\in P}q^{e_q}$ with $P$ the set of distinct odd prime divisors. The product formula $\sigma^*(n)=\prod_{p^e\parallel n}(p^e+1)$ follows by choosing each full component or omitting it. An odd solution greater than 1 would have exactly one component by the 2-adic valuation, which is impossible. Also 1 and powers of 2 are not solutions. Thus $a\ge1$, $P\ne\varnothing$.

Let $Y=2^a+1$, $x_q=q^{e_q}$ and $o(z)=z/2^{v_2(z)}$ for positive integers $z$. Let $\Omega$ count prime factors with multiplicity and $\omega$ count without multiplicity. Taking $\Omega$ of the defining equation gives
$$
K=\Omega(n)-2\omega(n)+3=\Omega(Y)+W,\qquad
W=\sum_{q\in P}\big(\Omega(x_q+1)-2\big).
$$
All summands in $W$ are nonnegative. Call an odd row *free* when $x_q+1=2p$ with $p$ an odd prime. Let $D$ be the number of other rows. The only nonfree row of zero cost is $x_q=3$, so $D\le W+1$. Put $L=\lceil\log_2 a\rceil$.

## Path lemma

Draw an arc $q\to p$ for each free row $x_q+1=2p$. All endpoints are in $P$ by the defining equation. This map is injective on its domain since $2p-1$ determines the component. The graph consists of $D$ disjoint finite directed paths (singletons allowed) and possibly directed cycles. There are exactly $D$ starts, the vertices without incoming arc.

On each path list in order the vertices $q_1,\ldots,q_k$ with $q_i\ge5$, $q_i\mid Y$, $e_{q_i}\ge2$, including the terminal vertex if eligible. Then

$$
 k\le 1+L,\qquad
 \prod_{i=1}^{k-1}e_{q_i}<4a.
$$

The empty product equals 1. No such vertices occur on cycles. Moreover, with $R=\#\{q\in P:e_q\ge2\}$,

$$
\begin{aligned}
\omega(Y)&\le D(2+L)+1,\\
R&\le D(1+L)+1+2W,\\
\#\{q\mid Y:\ q\text{ prime},\ q\not\equiv1\pmod{15}\}&\le 2D+2.
\end{aligned}
$$

If $b$ counts maximal chains of odd components under $x\mapsto 2x-1$, then $b\le D+R\le (W+1)(2+L)+1+2W$. The dependence on $a$ is logarithmic even when $\Omega(Y)$ is large.

### Proof

Put $u(q)=o(q-1)$. Every arc satisfies
$$
u(p)=o(q^{e_q}-1)=u(q)\,o(1+q+\cdots+q^{e_q-1}).
$$
This is nondecreasing along the path, even through arbitrarily many arcs from ordinary primes. For $e_q=1$ the value is unchanged. There is no monotonicity claim for the bases themselves.

Suppose $q\ge5$, $q\mid Y$, $e=e_q\ge2$ and the row is free. The exponent is $2^j$ with $j\ge1$. Indeed, an odd prime $d\mid e$ would give the proper even divisor $q^{e/d}+1>2$ of $2p$. Also $q\not\equiv7\pmod8$. Otherwise $2^{(q-1)/2}\equiv1\pmod q$ by the supplementary law for 2, so 2 has odd order, contradicting $2^a\equiv-1\pmod q$. Hence $v_2(q+1)\le2$. Factoring $q^e-1$ yields
$$
u(p)=u(q)\,o(q+1)\prod_{i=1}^{j-1}\frac{q^{2^i}+1}{2}.
$$
Here $o(q+1)\ge3$ since $q\ge5$ and $q+1$ is not a power of 2. Also $o(q+1)\ge(q+1)/4>u(q)/2$. For $i\ge1$ the corresponding factor is at least both $u(q)^{2^i}$ and $3^{2^i}$, by $q\ge2u(q)+1$ and $q\ge5$. In particular
$$
u(p)\ge3u(q),\qquad
\frac{u(p)}2\ge\max\left\{\left(\frac{u(q)}2\right)^e,\,2^{e/4}\right\}.
$$
For the last bound use $3^{e-1}/2\ge2^{e/4}$ for even $e\ge2$. These strict increases exclude such vertices on a cycle. For $k\ge2$ iteration and monotonicity give
$$
2^{\prod_{i<k}e_{q_i}/4}\le u(q_k)/2\le 2^{a-1}
$$
because $q_k\le Y$. This proves the product estimate. To see the stated count, if $k\ge3$ then $u(q_3)/2\ge9/2>4$. Therefore $u(q_k)/2>2^{2^{k-2}}$, forcing $2^{k-2}<a$ and $k\le1+L$. For $k=2$ we have $a\ge2$ since a prime at least 5 divides $Y$. Smaller $k$ are immediate.

The exact odd-part balance is
$$
Y\prod_{\text{nonfree }q}o(x_q+1)
=\prod_{q\in P}q^{e_q-1}\prod_{q\text{ start}}q.
$$
Indeed the free rows contribute each nonstart prime exactly once. An ordinary prime dividing $Y$ is necessarily a start. At most $2W$ repeated primes do not divide $Y$, since each needs at least one occurrence from the nonfree rows, and their total odd supply, with multiplicity, is at most
$$
\sum_{\Omega(x_q+1)\ge3}\big(\Omega(x_q+1)-1\big)\le2W.
$$
Counting the eligible vertices on paths, the possible repeated base 3 and the starts gives the first two bounds. Every free arc whose target has exponent 1 gives a link between actual odd components. Losing at most $R$ of the $|P|-D$ arcs gives the bound for $b$.

Finally, a free repeated base $q\ge7$ satisfies $q^e\equiv1\pmod3$ and $q^e\equiv\pm1\pmod5$. The negative sign would force $p=5$, hence $q^e=9$, impossible. Thus $p\equiv1\pmod{15}$, a condition preserved by every subsequent free arc. This excludes any repeated base $q\ge7$ outside that class on a cycle, and allows at most one per path. The ordinary prime divisors of $Y$ are starts. Adding 3 and 5 proves the final residue bound. $\square$

## Consequences and limitation

For example,
$$
 W\ge\max\left\{0,\frac{\omega(2^a+1)-1}{2+\lceil\log_2 a\rceil}-1,\ 
 \frac{\#\{q\mid 2^a+1:\ q\text{ prime},\ q\not\equiv1\pmod{15}\}-4}{2}\right\}.
$$
These are lower bounds. A large exponent at the last eligible vertex of each path is not covered by the product estimate. A long stretch of ordinary primes also preserves $u$ exactly. Neither issue can be resolved simply by replacing $K$ with $W$ in a fixed-chain finiteness theorem.
