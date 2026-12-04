# Two source bounds at arbitrary depth

Let $U_2(a)$ and $U_5(e)$ be the ordinary-prime closures of $2^a+1$ and $5^e+1$. At each ordinary prime $p\ne2,5$, all ordinary divisors of $p+1$ are admitted. Multiplicities and collisions are permitted and no budget equality is assumed. At a vertex write
$$
p+1=2^h5^wJ,\qquad (J,10)=1.
$$
Then
$$
\begin{aligned}
 p\in U_5(e),\quad w>0
 &\implies 2w+1\le e,\qquad 2^{h-1}5^{2w}J\le5^e,\\
 p\in U_2(a),\quad a\ge7
 &\implies 2h+1\le a .
\end{aligned}
$$
In the binary case there is also $2^{2h-1}5^wJ<2^a$ except when $p=2^a+1$ is itself prime. The estimates include internal vertices at any depth, including vertices with several ordinary children and with different paths to the source. By comparison, the [stronger endpoint estimates](../supply-and-anchors-20261204/TIP_RESIDUE.md) concern a run whose final label divides the designated source.

## The affine path

Given an ordinary vertex $p$, choose any path $p=p_0<p_1<\cdots<p_l$ with $p_i+1=m_i p_{i-1}$, ending at a divisor of the source $Y$. Each $m_i$ is an even integer at least 2. Write $Y=kp_l$, $A=k\prod_i m_i$. Then $Y=Ap-B$ for some integer $0\le B<A$. Indeed $B/A=\sum_{i=1}^l1/(m_1\cdots m_i)<1$. For $l=0$, $A=k$, $B=0$; for $l=1$, $B=k$. Choosing one path suffices, regardless of any overlapping or repeated factors.

If $Y=1+q^s$, $x=q^u\mid p+1$ and $1\le u\le s$, reduction modulo $x$ gives
$$
x\mid A+B+1,\qquad x\le 2A,\qquad A(p-1)\le q^s .
$$
The last inequality follows from $Ap-B\ge A(p-1)+1$.

## Five source

Here $x=5^w\le5^e$ since an ordinary divisor of $Y$ is at most $Y/2$ and the path ascends. With $S=(p+1)/x$ even, $S\ge2$. Thus
$$
x(x-1)\le A(p-1)\le5^e,\qquad Sx^2\le2\cdot5^e+2x.
$$
For $x\ge5$ the first inequality forces $2w\le e$. The second then gives $S\le2\cdot5^{e-2w}$ by integrality. If $e=2w$ then $S=2$, and
$$
\frac{x}{2}\le A\le\frac{x^2}{2x-2}<\frac{x+2}{2}.
$$
Consequently $A=(x+1)/2$ is odd, since $x\equiv1\pmod4$. But $k=(5^e+1)/p_l$ is even, and $k\mid A$. This rules out equality.

## Binary source

Suppose $h\ge3$ and put $x=2^h\ge8$, $S=(p+1)/x$ odd. Here $h\le a$ for $a\ge2$ since $p\le2^a+1$ implies $p+1\le2^a+2<2^{a+1}$. We have
$$
x(x-2)/2\le2^a,\qquad Sx^2\le2^{a+1}+2x.
$$
The first inequality forces $a\ge2h-1$. If $a=2h-1$ the second forces $S=1$. Since $p=x-1$,
$$
\frac{x^2/2+1}{x-1}\le A\le\frac{x^2/2}{x-2}.
$$
The only integer in this interval is $A=x/2+1$. Thus $B=x/2-2>0$ while $A$ is odd. Every ordinary transition would make $A$ even, and zero transitions would force $B=0$. This excludes $a=2h-1$.

When $a=2h$ the same inequality forces $S=1$ by oddness and $x\ge8$. The interval $[(x^2+1)/(x-1),x^2/(x-2)]$ contains only $A=x+2$, giving $B=x-3$. Since $k$ is odd and $v_2(A)=1$, there is exactly one ordinary transition. Hence $k=B$ and $A\ge2B$, forcing $x\le8$. Equality occurs at $a=6$, $h=3$, $p=7$, via $65=5\cdot13$ and $13+1=2\cdot7$. For $a\ge7$ we obtain $2h+1\le a$; this also holds immediately for $h=1,2$. The inequality for $S$ gives $S\le2^{a-2h+1}+2/x$. For $x\ge4$ integrality and oddness give $S<2^{a-2h+1}$. At $h=1$ the last fraction equals one; the potentially larger odd value would give $p=2^a+1$ at equality (equivalently $S=2^{a-1}+1$). Every other odd $S$ is strictly below $2^{a-1}$. In the exceptional prime case $h=1$ and $2^{2h-1}5^wJ=2^a+2$.

## Bounding an entire source closure from one marked vertex

Use the uniform notation $Y=q^s+1$, $u=v_q(p+1)$, $d=s-2u$, $t=q^d$, $x=q^u$, and $S=(p+1)/x$. For $q=5$ assume $u>0$; for $q=2$ assume $s\ge7$ and $u\ge3$. Thus $d\ge1$. The bounded positive integer $Q=(A+B+1)/x$ satisfies
$$
SA=tx+Q,\qquad (SQ-t)A-tB=Q^2+t.
$$
Indeed $Y=ASx-(A+B)=t x^2+1$. Also $S\le2t$ by the preceding estimates and
$$
Q\le \frac{2A}{x}\le\frac{2tx}{Sx-2}.
$$
For the five source $S\ge2$, $x\ge5$, giving $Q\le5t/4$. For the binary source $S\ge1$, $x\ge8$, giving $Q\le8t/3$.

At a partially traversed descending path from the original source write $Y=Kz-T$, where initially $z$ is the source prime, $K=k$ and $T=0$. A next descent $z=mz'-1$ updates the coefficients to $K'=Km$, $T'=T+K$. Since $0\le T<K$ and $m\ge2$, we have $0\le T'<K'$. Along the fixed path to $p$, $K'\mid A$ and $B\equiv T'\pmod {K'}$. The determinant identity therefore shows
$$
k\mid Q^2+t,\qquad K'\mid Q^2+t(T'+1),\qquad
m\le Q^2/K+2t.
$$
Consequently **every individual path multiplier, every cofactor $k$, and every ordinary prime in this source closure outside the marked path** are strictly below $L_q$, where
$$
L_5=2\cdot5^{2d},\qquad L_2=9\cdot2^{2d}.
$$
For the five bound use $25/16+2/5<2$, and for the binary bound use $64/9+2/2<9$. Every alternative ordinary prime factor of the original source divides $k$, each sibling at a path transition divides $m$, and all ordinary children below $p$ divide $S$. Every descendant of such a label is smaller. This argument remains valid with overlapping closures and repeated ordinary occurrences.

For any other vertex of the five closure, even an ancestor or descendant of the marked vertex, its charge $w'$ satisfies
$$
w'\le2d-1,\qquad 4w+w'\le2e-1 .
$$
Indeed at any vertex of the designated path above $p$, the step multiplier retains $2\cdot5^{w'}$ as a divisor and is strictly below $2\cdot5^{2d}$. Outside this path an ordinary sibling or another ordinary root divides an *even* multiplier or source cofactor, so its size is strictly below $5^{2d}$. Children below the marked vertex divide the even integer $S$ and have size at most $S/2\le5^d$. Ordinary descendants are smaller. This covers all vertices even if closures merge. Interchanging the marks yields $w_1+w_2\le(4e-2)/5$ for any two distinct charges.

Also suppose distinct occurrences of $r$ original odd source primes $c_i$ are chosen from the factorization of $Y$, each carrying a descendant with positive charge $w_i$ (the initial source prime itself is allowed). Then
$$
4\sum_{i=1}^r w_i\le(r+1)e+
\left\lfloor(r-1)\log_5 2\right\rfloor .
$$
To see this, $\prod_i c_i\le Y/2$, so $2Y^{r-1}\le\prod_i(Y/c_i)<2^r 5^{2\sum(e-2w_i)}$. In particular $4(w_1+w_2)\le3e$ for two source-prime occurrences. If an odd $j\ge3$ divides $e$, both factors in the decomposition $(5^{e/j}+1)((5^e+1)/(5^{e/j}+1))$ are at least $5^{e/j}+1$. For any of the possible top primes, $k\ge5^{e/j}+1$, whence $e/j\le2(e-2w)$. This applies to internal as well as terminal charges.

## A necessary joint budget inequality

Write $H_5=\sum_{U_5(e)}h_p$, $W_5=\sum_{U_5(e)}w_p$ and $\delta=e-W_5$. The [single-source deficit identities](../supply-and-anchors-20261204/EVEN_SUPPLY.md) give $\delta\ge1$ and $2^{H_5}<2\cdot5^\delta$ even with overlapping or repeated factors. For every positive marked charge $w$ in this closure put $d=e-2w$. There are at most $H_5-1$ other labels. Whence
$$
e-\delta=W_5\le w+(H_5-1)(2d-1),\qquad
e+d < \bigl[2+2\log_2(5)(2d-1)\bigr]\delta.
$$
In particular, for a joint exponent pair put $X=v_5(2^a+1)+\sum_{p\in U_2(a)}w_p$. If the union supplies $B_5\ge e$, then $\delta\le X-\sum_{U_2(a)\cap U_5(e)}w_p$. This yields an explicit lower bound on the binary-side supply, after removal of shared charges. In the exact disjoint case $X=\delta$. The estimate is strongest near $w=e/2$: any sequence of such pairs with $d=o(e)$ needs $X\gg e/d$, in addition to the previously known lower bound on $X$ in terms of $\log e$.

## The cost in ordinary collisions of a nearly maximal valuation

Let $E$ be the sum of the excess ordinary incoming multiplicities above one in the closure of the *single* source. For either $q=2$ or $q=5$ in the preceding domain, we have, with effective absolute implied constants,
$$
u+d\ll\big(q^{2d}+(1+d)E\big)\log(2+u+d). \tag{1}
$$
In a collision-free source, in particular in any exact FiveSupport solution, this gives
$$
s-2u\ge\frac{\log s-\log\log(2+s)}{2\log q}-O(1).
$$
This lower bound applies to every vertex of arbitrarily large valuation, with no depth bound. One can include five vertices with $u=0$ and binary vertices with $u\le2$ in the last displayed asymptotic after enlarging the constant.

To prove (1), factor $A=2^H5^W D_0$, where $(D_0,10)=1$. The factors of $A$ are the source cofactor and the path multipliers. They are taken from the source factorization and the $p_i+1$ at distinct upper vertices, with one designated predecessor occurrence removed from each. Hence the exponent of every ordinary prime in $D_0$ is at most its actual incoming multiplicity. Also each of its primes is $<L_q$. By the elementary Chebyshev estimate $\sum_{\ell\le L,\,\ell\text{ prime}}\log\ell=O(L)$,
$$
\log D_0\le O(L_q)+E\log L_q=O\big(t^2+(1+d)E\big).
$$
As $Q<q^{u+d}$, the valuation $v_q(SA)=v_q(Q)$ removes only a factor at most $Q$. Write $SA=C r^v$, where $r$ is the other one of 2 and 5, taking $v=v_r(A)$. Thus $C=S q^{v_q(A)}D_0$ and $\log(2C)\ll t^2+(1+d)E$. Moreover $v\ll u+d$ follows from $SA=q^{u+d}+Q<2q^{u+d}$. The nonzero linear form
$$
0<\log C+v\log r-(u+d)\log q=\log(1+Q/q^{u+d})\le Q/q^{u+d}
$$
has logarithm bounded below by $-O(\log(2C)\log(2+u+d))$, by Matveev's theorem on rational linear forms in logarithms with at most three logarithms of positive rationals in degree one. Omit trivial entries $C=1$ or $v=0$. The heights of $q,r$ are absolute constants and the remaining height is $\log C$. In the linear-form expression, multiplicative dependence among the three entries does not obstruct the standard nonzero-form estimate. Alternatively, remove any powers of $q$ and $r$ dividing $C$ and absorb their exponents into the coefficients, whose sizes stay $O(u+d)$. Taking logarithms in the upper estimate and using $Q\ll t$ gives the desired bound for $u$. When $d>u$ the bound for $u+d$ is immediate from $d=O(t^2)$. [E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers II*, Izvestiya Mathematics 64 (2000), 1217–1269](https://www.mathnet.ru/eng/im314).

Even allowing arbitrarily many collisions, for each fixed $d$ there are effectively only finitely many possible $u$. Every prime factor of $S,A,Q$ lies below $L_q$ and $q$ is also below that bound. The two nonzero rational numbers $SA/Q$ and $-q^{u+d}/Q$ are units on this finite set of primes and sum to one. The effective rational $S$-unit equation bounds their heights in terms of $d$ and $q$. The denominator $Q\ll q^d$ is also bounded. Thus $s-2u\to\infty$ uniformly on unbounded $s$, without any incidence assumption. Using the explicit height estimate, $\log(u+2)=O(L_q)$: for all primes up to $L_q$ their number is $O(L_q/\log L_q)$, the logarithm of the rational $S$-regulator $\prod_{\ell\le L_q}\log\ell$ is $O(L_q)$, and the logarithm of the explicit field-degree-one constant in Theorem 1 is $O(|S|\log(2|S|))=O(L_q)$. Consequently, even in this generality $s-2u\ge(\log\log(3+s))/(2\log q)-O(1)$. [K. Győry and K. Yu, *Bounds for the solutions of S-unit equations and decomposable form equations*, Acta Arithmetica 123 (2006), Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83173).

## Exact checks

[verify_ancestor_bounds.py](verify_ancestor_bounds.py) traces every possible ascending path separately, using the preexisting certified factorizations. It checks both local bounds, the determinant at each partial descent, the off-path exclusions, the ordinary multiplicity budget, and the simultaneous five-top and composite-index inequalities. For binary indices 1 through 32 it visited 215 paths; for five indices 1 through 20 it visited 192 paths. The five known integers all passed the defining integer equality. The exact FiveSupport instances among them are 60, 87360 and Wall's number. The integer 6 lacks a five block and 90 has a repeated three block. At $(1122,43)$ the binary closure has 163 vertices, 222 excess occurrences and 424 paths; the five closure has 22 vertices, 16 excess occurrences and 39 paths. On the union, $(B_2,B_5)=(320,57)$ and the excess is 238, so the collision-free corollary is not applied. [Output](ANCESTOR_CHECKS.txt)

[PathCofactors.lean](PathCofactors.lean) verifies the affine one-step update and strict intercept bound, the determinant identity, the partial-path divisibility, and rejection of an ancestral valuation above the resulting cap. These five Lean declarations use only the standard axioms listed in the [compilation log](PATH_LEAN_LOG.txt). The conversion from an actual closure to paths and the analytic height estimates are given in the paper proof above.
