# Simultaneous finite closure and dyadic balance with subpower abundance error

There is an absolute $c>0$ and a sequence of genuine integers with anchor count $m\to\infty$, all source factors in the prime support (including every primitive factor), exact binary valuation, and
$$
 0<2-\frac{\sigma^*(N)}N
 \le \exp\!\left(-c\,\frac{\log m}{\log\log m}\right).
$$
The retained collision at 3 keeps these integers from being unitary perfect. This strengthens the fully closed model's rate as a function of the rank; it is an obstruction to proofs based solely on treating a small error in abundance as impossible. The proof builds a binary source with a large *known* deficit in its binary returns, then uses the [fully closed and exactly dyadically balanced construction](FULLY_CLOSED_MESH.md). All logarithms are natural.

## A large common packet of roots competing for 3

There exist arbitrarily large odd exponents $a$ such that at least $\exp(c_0\log a/\log\log a)$ **distinct prime divisors** $p$ of $2^a+1$ satisfy $3\mid p+1$. We use a variant of the divisor/shared-multiplier argument of Prachar, Adleman–Pomerance–Rumely and Alford–Granville–Pomerance, prescribing $p\equiv11\pmod{24}$ so that the divisors become binary roots and subsequently feed 3.

Specifically, the prime distribution input is [Alford, Granville and Pomerance, *There are infinitely many Carmichael numbers*, Annals of Mathematics 139 (1994), Theorem 2.1](https://math.dartmouth.edu/~carlp/PDF/paper95.pdf#page=11). Its equal-parameter specialization implies that for each large $x$, outside multiples of $O(1)$ exceptional integers each exceeding $\log x$, every modulus $D\le x^{1/4}$ and every reduced class $b\bmod D$ has
$$ \sum_{p\le x,\ p\equiv b\ (D)} \log p\ \ge\ x/(2\varphi(D)). $$
Indeed their admissible density exponents contain every $A>12/5$; use $A=3$ and fixed $0<\delta<1/12$, $\epsilon=1/2$ in that theorem. No moving-modulus equidistribution stronger than this established result is required.

Put $x=e^y$ and take the primes in $(y/2,y]$, with $y$ large. For every exceptional integer dividing 24 times their squarefree product, delete one of the primes dividing that integer and lying in this interval. Such a prime exists since each exceptional integer exceeds $y>24$. Only $O(1)$ primes are deleted, and no exceptional integer divides 24 times the product of the survivors $V$. Write $n=|V|\sim y/(2\log y)$ and $L=\lfloor n/8\rfloor$. For each product $d$ of $L$ distinct members of $V$, CRT gives a reduced class $p\equiv1\pmod d$, $p\equiv11\pmod {24}$. We have $\log(24d)\le\log24+L\log y=(1/16+o(1))y$, so the uniform estimate applies. It yields $\gg x/(y^{L+1})$ primes for each $d$, with an absolute implied constant.

For every such pair take the positive odd integer $k=(p-1)/(2d)\le 2^{L-1}x/y^L$. By pigeonhole one common $k$ yields at least
$$ \gg\frac{\binom nL}{2^L y}\ge\frac{4^L}{O(y)} $$
different pairs, since $\binom nL\ge (n/L)^L$. For fixed $k$ the primes $p=2kd+1$ are distinct. Let $a=k\prod_{r\in V}r$; it is odd and $\log a\asymp y$. For each selected prime, $kd=(p-1)/2$ divides $a$ with odd quotient. As $p\equiv3\pmod8$, Euler's criterion gives $2^{kd}\equiv-1\pmod p$, hence $p\mid2^a+1$. Meanwhile $p\equiv2\pmod3$, so $3\mid p+1$. The claimed bound follows from $L\asymp y/\log y$.

There is also a proof of the weaker statement with an arbitrarily large *fixed* power $(\log a)^M$ in place of the exponential, using only Siegel–Walfisz. Hold $L>M+2$ fixed and allow all primes in the interval. Every modulus $24d\ll_L(\log x)^L$ now lies in its uniform range. The count for a common $k$ is $\gg_L y^{L-1}/(\log y)^L$. This version does not use the exceptional-divisor step.

## From forced arrivals to the final rate

Let $U$ be the singly expanded odd prime closure of $2^a+1$, $H=\sum_{p\in U}v_2(p+1)$, $F=\prod_{p\in U}(1+1/p)$, and $D$ the ordinary excess product counting the binary source and these distinct shifted rows. All forced roots above are distinct ordinary vertices, and $3\in U$ since $a$ is odd. Thus $v_3(D)$ is at least the number of selected roots, because 3 receives one direct source copy as well. The normalization $2^H D=(2^a+1)F$, together with $H=O(a)$ and $\log F=O(\log(2+a))$ from the [preceding elementary estimates](FULLY_CLOSED_MESH.md), gives
$$
 \Delta=a-H\ge \exp(c_1\log a/\log\log a),\qquad \log D=O(\Delta)
$$
for large $a$ in this family, after decreasing $c_1>0$.

In the proof of FULLY_CLOSED_MESH, the special shape $a=3^j$ is used only to supply a diverging $\Delta$ and $\log D=O(\Delta)$. The smooth-bottom tail bound, first crossing $\Delta\ll B/\log B$, integer correction to exact dyadic balance, and signed untuned gap therefore hold verbatim for the present odd $a$. Even just the first zero-cost tuning stage yields $0<2-\sigma^*(N)/N\ll B^{-1/2}$. Now $B\gg\Delta$ and $m\le a+1$, and $u\mapsto\log u/\log\log u$ is increasing for all sufficiently large $u$. These prove the displayed rate with an absolute $c>0$. The crossing $B\to\infty$ retains arbitrarily many repeated odd prime bases, so $m\to\infty$. The large bulk of odd singleton rows $p\in(\sqrt{2B},B]$, $p\equiv2\pmod3$, is unchanged; its supply far exceeds $v_3(N)=O(\log B)$.

The companion [finite arithmetic controls](verify_multiroot.py) verify the CRT, common multiplier, quadratic character and order implications by exact modular powering. The prime distribution lower bound and asymptotic conclusion are mathematical arguments, not extrapolations from those counts.
