# A large order for 5 forces a power gain in $M_2$

Use the odd-$e$ H2 hypotheses and notation of [PROOFS.md](PROOFS.md). Fix $0<\delta<1$. Along exceptional primes $s=q\to\infty$ with $M_2\le q^{1+\delta}$,
$$
 \operatorname{ord}_q(5)\le q^{\delta+o(1)}.                        \tag{1}
$$
Here, for each $\varepsilon>0$, the bound $q^{\delta+\varepsilon}$ holds for all sufficiently large such $q$, uniformly over the forests. Consequently, if $0<\theta\le1$, then for every $\varepsilon>0$, sufficiently large prime exponents $q=s$ with $\operatorname{ord}_q(5)\ge q^\theta$ satisfy
$$
 M_2>q^{1+\theta-\varepsilon}.                                     \tag{2}
$$
Nonexceptional primes already satisfy the stronger $M_2>q^2$. The hypothesis on the multiplicative order in (2) leaves the low-order prime branch open.

## Child budget of the charged factor

The factor $N$ has a zero-charge root with child product at least $6q+1$. The roots $p\mid D=C_q/5$ are disjoint from it. Within $D$ write
$$
 p=2\cdot5^{w_p}J_p-1,\qquad
 J=\prod_{p\mid D}J_p<q^\delta/6,\qquad W=\sum_{p\mid D}w_p.
$$
Let $r$ count the roots with $J_p>1$. From each such $J_p$ choose one prime factor. The chosen primes are distinct by unique ordinary supply, and their product divides $J$. Therefore $r!\le J$ and Stirling's formula gives
$$
 r\le(\delta+o(1))\frac{\log q}{\log\log q}.                        \tag{3}
$$
Indeed any $r\ge(\delta+\eta)\log q/\log\log q$ would give $\log(r!)\ge(\delta+\eta+o(1))\log q$ for fixed $\eta>0$, a contradiction. This estimate applies uniformly including bounded $r$.

## Ordered prefixes of $D$

List all $t$ roots of $D$ in increasing order $p_1<\cdots<p_t$. Put $F=\prod_i(1+1/p_i)$, $f_j=\prod_{i=1}^j(1+1/p_i)$ including $f_0=1$, and
$$
 \rho=\frac{5D}{2^q}=1+\chi(q)2^{-(q-1)/2}+2^{-q},\qquad
 V=5^{1+W}2^{t-q}J=\rho F .
$$
The equality follows by multiplying $p_i+1$ and dividing by $D=\prod_i p_i$. For $0\le j\le t$ let $\Lambda_j=V/f_j-1$. Every prefix satisfies
$$
 v_5(V/f_j)=1+\sum_{i>j} w_{p_i}>0,
$$
so $\Lambda_j\ne0$, including the exhausted prefix. Each root $p_i\ge12q+1$; since $D<2^{q+1}$, we have $t=O(q)$. The full $F<2$ follows from the exact balance, since $(1+2^{-a})(1+5^{-e})\prod_{p\in P}(1+1/p)=2$. Thus $2^t5^W J=D F<2^{q+2}$, giving $W=O(q)$.

For $j<t$, $F/f_j-1\le 2\sum_{i>j}1/(p_i+1)$ by bounding $1-f_j/F$ and using $F/f_j<2$. Since $\rho$ is bounded, there is an absolute $C_1>0$ such that
$$
 |\Lambda_j|\le C_1\big(q/(p_{j+1}+1)+2^{-(q-1)/2}\big).
 \tag{4}
$$
At $j=t$ only the second term is needed.

Apply the multiplicative rational version of Matveev's lower bound to
$$
 1+\Lambda_j=2^{t-q}5^{1+W}(J/f_j).
$$
The rational third base has height at most $x_j=1+\log J+\sum_{i\le j}\log(p_i+1)$, since the unreduced numerator is $J\prod_{i\le j}p_i$ and the denominator is $\prod_{i\le j}(p_i+1)$. The fixed first two bases have constant heights and the exponents have absolute value $O(q)$. Omit trivial bases and zero exponents. Thus, with an absolute constant $C_2$,
$$
 -\log|\Lambda_j|\le C_2 x_j\log(2q).                               \tag{5}
$$
This applies the three-logarithm argument from the earlier [five-source prefix proof](../leaf-order-cap-20261203/README.md) to a different packet, whose normalization at 5 gives prefix nonvanishing even at exhaustion. See also Matveev, [*An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers. II*](https://doi.org/10.1070/IM2000v064n06ABEH000314), and the multiplicative formulation cited in that earlier proof.

Combining (4) and (5) gives an absolute $C_3$ such that
$$
 \min\{q,\log(p_{j+1}+1)\}\le C_3 x_j\log(2q) \quad(j<t),\qquad
 q\le C_3 x_t\log(2q) \quad(j=t).
\tag{6}
$$
For the first bound, the logarithm of the sum on the right of (4) costs a fixed constant and an additive $O(\log(2q))$ after taking the minimum; for the second one use the exponential decay at exhaustion.

Choose $U=1+C_3\log(2q)$ and $P=(1+\log J)U^{r+1}$. By (3) and $J<q^\delta$,
$$
 \log P\le O(\log\log q)+(r+1)(\log\log q+O(1))
       \le(\delta+o(1))\log q .
$$
In particular $P<q$ for large $q$. While the first $j\le r$ roots are internal, induction gives $x_j\le(1+\log J)U^j$. In (6) the bound on the right is then $<P<q$; exhaustion is impossible and $\log(p_{j+1}+1)<P$. More precisely $x_{j+1}\le U x_j$, which supplies the induction step. There must be a leaf among the first $r+1$ roots. For it $J_p=1$, hence $p=2\cdot5^{w}-1$ and $6q\mid5^w-1$. As $p>1$, $w>0$. We conclude
$$
 \operatorname{ord}_q(5)\le w=\log((p+1)/2)/\log5<P\le q^{\delta+o(1)}.
$$
This proves (1). For (2), first take $0<\varepsilon<\theta$ and use (1) with $\delta=\theta-\varepsilon$; this is positive and less than $1$. Infinitely many violations of (2) would contradict the fixed positive gap between $\delta$ and $\theta$. The result for larger $\varepsilon$ follows by monotonicity. None of these inequalities supplies an upper bound on $M_2$.

## Counting realized prime exponents using the distinguished multiplier

Fix $C>0,\ 0<\delta<1$, and put
$$
 H=10^{320},\qquad \kappa=(1-\delta)/H,\qquad \beta=\delta-\kappa .
$$
Consider distinct prime exponents $q\in[Q,2Q)$ for which there exists odd-$e$ H2 data with $T=M_2/q\le Cq^\delta$. For sufficiently large $Q$ only the exceptional primes can occur, since the other cases have $M_2>q^2$. There are $O_{C,\delta}(1+Q^\beta)$ such prime exponents. If $\beta<0$ there are none for sufficiently large $Q$. This gives a fixed saving of $\kappa$ in the exponent when $\beta>0$.

Indeed $T<q$ for large $q$, and the [Gaudron proof](GAUDRON.md) gives $\log(36q/T)<H\log(2k)$ at the distinguished zero-charge root $J_0=1+6kq$. Thus
$$
 2k>(36/C)^{1/H}q^\kappa,\qquad
 J<\frac{T}{6k}<\frac C3(C/36)^{1/H}q^\beta.
 \tag{7}
$$
Here $J$ refers to the child product of the charged packet $D$. Since $J\ge1$, $\beta<0$ is impossible for all large $q$. At $\beta=0$, (7) gives $J=O_C(1)$; for $C=1$ it already gives $J<1$.

There are two ways to count the remaining $q$.

1. **Recover $q$ from an actual leaf.** If $\beta>0$, (7) and (3)–(6) with $J=O_C(q^\beta)$ yield a leaf in $D$ with $1\le w\le q^{\beta+o(1)}$. The $o(1)$ is uniform for fixed $C,\delta$. If $\beta=0$, the bounded $J$ gives bounded $r$, so the same iteration gives $w\le(\log q)^{O_C(1)}$. Crucially $w$ fixes the integer $p=2\cdot5^w-1$, and for an actual leaf this is a prime with $\operatorname{ord}_p(2)=4q$ by the inherited exact order for this packet. Thus a given $w$ is a witness for at most one $q$. This yields $Q^{\beta+o(1)}$ exponents if $\beta>0$, or a polylogarithmic bound if $\beta=0$.
2. **Use the charged congruence at a common higher precision.** Every root in $D$ has $5^w>36kq/T$. By (7), this exceeds $B_C q^{1-\beta}$, with $B_C=(18/C)(36/C)^{1/H}>0$. Set $h=\lfloor\log(B_C Q^{1-\beta})/\log5\rfloor$, positive for large $Q$. All these roots are $-1\bmod5^h$ and $D=-1\bmod5$, so $D=-1\bmod5^h$. For either fixed $q\bmod8$, the [charged-factor isometry](../squarefree-signed-20261204/README.md) implies that all eligible $q$'s lie in at most one residue class modulo $8\cdot5^h$. Hence there are at most $2(1+Q/(8\cdot5^h))=O_{C,\delta}(1+Q^\beta)$ possibilities, including $O_{C,\delta}(1)$ at $\beta=0$.

The leaf argument uses the full exact-order identity; knowing only $\operatorname{ord}_q(5)\mid w$ would not identify $q$ uniquely. The congruence count permits infinitely many dyadic intervals with surviving exponents.
