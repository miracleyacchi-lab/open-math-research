# A lower bound on the children of every mixed binary packet

Work under the odd-$e$ H2 hypotheses. Write $a=2s$. For $d>1$ dividing $s$ let $Q_d=\Phi_{4d}(2)$, and write $M_{2,d}=\prod_{p\mid Q_d}J_p$ for the product of the ordinary child products of its distinct prime roots. For each root $p$, the inherited order and balance give
\[
 p=2\cdot5^{w}J_p-1,\qquad 2d\mid 5^{w}J_p-1.
\]
Every child belongs to at most one root, and the root sets of different packets are disjoint. We use the [total packet valuation](../composite-binary-20261203/README.md) for $\omega(d)\ge2$,
\[
 v_5(Q_d-1)=1+v_5(\varphi(d)).
\]
All divisors here are prime to 5. This result applies even to packets for which neither signed part was previously shown to have a zero-charge root.

## A root bound for two prime bases

Let $d=q^i r^j$ with $q,r$ distinct primes, $i,j\ge1$. Put $A=q^i,B=r^j,u=v_5(q-1),v=v_5(r-1)$. There exists a root with
\[
 J_p>\frac4{25}(AB)^{1/3}.
\]
If some root has charge zero, choose it. Otherwise all roots are $-1\pmod5$, while $Q_d\equiv1\pmod5$. The root count is even. At the minimum charge $w$, this also gives $Q_d\equiv1\pmod{5^w}$, so $w\le1+u+v$. This inequality holds for the zero-charge choice too.

Write $5^wJ_p=2AB L+1$. The integer $L$ is positive, since equality $5^wJ_p=1$ would give $p=1$. For $h=\min(w,u)$ we have $A\equiv1\pmod{5^h}$, so $5^h\mid 2BL+1$. Thus $2BL\ge(4/5)5^h$: for $h>0$ use $5^h-1\ge (4/5)5^h$ and for $h=0$ use positivity. As $w-h\le1+v$, we obtain
\[
 J_p>\tfrac4{25} A/5^v\ge\tfrac4{25} A/B.
\]
Interchanging the two bases gives $J_p>(4/25)B/A$. Take instead $h=\min(w,u,v)$. Then $5^h\mid 2L+1$ and $w-h\le1+\max(u,v)$, giving
\[
 J_p>\tfrac4{25} AB/5^{\max(u,v)}\ge\tfrac4{25}\min(A,B).
\]
For $m=\min(A,B),\ H=\max(A,B)$ the cube of $\max(m,H/m)$ is at least $mH$, proving the claim.

When $d=qr$ is squarefree, the [squarefree signed-packet theorem](../squarefree-signed-20261204/README.md) separately gives $M_{2,d}\ge7$. Combining lower bounds on the same product by their geometric mean gives
\[
 \boxed{M_{2,qr}>\sqrt{28/25}\,(qr)^{1/6}>(qr)^{1/6}.}
\]
This step applies the two bounds to one product without requiring different witnesses.

## Consequences for composite exponents with at least two distinct prime factors

Let $R=\omega(s)\ge2$, let $B_0$ be the product of the primes in the two exceptional residues $67,3649\pmod {5000}$ that occur to exponent one in $s$, and write $\delta_0=1/(10^{320}+1)$ as in the [fixed-power theorem](GAUDRON.md).

* If $B_0=1$, the disjoint squarefree two-prime packets contribute more than $\operatorname{rad}(s)^{(R-1)/6}$. The inherited [prime-power layer bounds](../mixed-sign-pairs-20261204/README.md) give at least $q^{2m}$ over the pure $q$ layers for each $q^m\parallel s$, with a possible factor $7/9$ for $q=3,m=1$. For $m\ge3$ their exponent is at least $m(m+1)/2+\lfloor m/2\rfloor^2\ge2m+m/3$. For $m=1,2$ the two-prime contribution at $q$ has exponent at least $1/6\ge m/12$. When $3\mid s$, fix one other prime $r\ge7$. The proof with $v_5(3-1)=0$ gives $M_{2,3r}>(4/25)r$ as well as $M_{2,3r}\ge7$. Its geometric-mean lower bound $\sqrt{28r/25}>(9/7)(3r)^{1/6}$ for $r\ge7$ absorbs $7/9$ while retaining the pair exponent. Hence **$M_2>s^{2+1/12}$**.
* Suppose $B_0>1$. The [mixed pair theorem](../mixed-sign-pairs-20261204/README.md) gives a stronger product $M_{2,qr}>2qr$ for every pair containing a prime factor of $B_0$. Multiply only these pair bounds and the pure-prime-power bounds. The argument of [the fixed-power theorem](GAUDRON.md) applies locally to $M_{2,q}$ whenever $q\mid B_0$: the congruences, budget $J_0J\le M_{2,q}$ and signed factor sizes are all properties of the single packet $Q_q$. These primes thus contribute exponent greater than or equal to $1+\delta_0+(R-1)=R+\delta_0$ after the pairs. Every other prime occurs in at least one of those pairs, giving an extra exponent at least one, sufficient for $m=1,2$. For $m\ge3$ the pure layers already have surplus $m/3$. At least one pair is present, so its factor 2 absorbs the possible factor $7/9$. Consequently **$M_2>s^{2+\delta_0}$**, and for **$R\ge3$** one obtains **$M_2>s^{2+1/12}$**.

If $R=2$, $B_0>1$ and $s=q r^m$ with $q\mid B_0$ and $m\ge2$, there is a further disjoint packet at $d=qr^2$. Since $v_3(s)\le1$, we have $r\ge7$, and $q\ge67$ in the exceptional classes. Thus $d\ge67\cdot49>(25/4)^4$, and the two-base root bound gives $M_{2,d}>(4/25)d^{1/3}>d^{1/12}$. This supplies the extra exponent $1/12$ on $q$ beyond its local exponent $1+\delta_0$ and its exponent one in the $qr$ pair. The other prime already has sufficient surplus. Consequently $M_2>s^{2+1/12}$ here as well. Among $R\ge2$, the only cases for which the preceding estimates give only the smaller gain $\delta_0$ are squarefree products of exactly two primes, at least one in the exceptional classes.

Both conclusions concern only the odd-$e$ H2 setting. They do not establish an upper bound for $M_2$ or for the exponents.
