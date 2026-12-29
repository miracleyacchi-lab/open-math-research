# Divisors on an invariant affine variety

**Lemma.** Let $V\subseteq\mathbb A^m_{\mathbb Q}$ be irreducible over $\mathbb Q$. Suppose the coordinatewise polynomial map $G=(G_1,\ldots,G_m)$ has nonconstant components in $\mathbb Q[t]$ and maps $V$ onto $V$. Suppose for some $i$ the coordinate projection $x_i:V\to\mathbb A^1$ is dominant and the rational numbers $G_i^{\circ n}(0)$, $n\ge0$, are pairwise distinct. Let $P\in\mathbb Q[x_1,\ldots,x_m]$ be divisible by $x_i$ and nonzero on $V$ as a rational function. Then no $D\in\mathbb Q(V)^\times$ satisfies
$$
 D\circ G=D\,P.
$$

**Proof.** Let $A=\mathbb Q[V]$, $L=\operatorname{Frac}(A)$ and let $B$ be the integral closure of $A$ in $L$. We use standard facts about affine varieties, including finiteness of normalization over a field, the principal ideal theorem, and the discrete valuation rings at height-one primes in a Noetherian normal domain.

The map $G$ is finite since each $x_j$ satisfies a monic equation over the image of the coordinate ring, obtained from $G_j(t)-G_j(x_j)$ by dividing by the leading coefficient. On $V$ it gives an injection $G^*:A\to A$ and hence $G^*:L\to L$. This sends $B$ into $B$ by integrality. The ring $B$ is finite over $G^*(A)$, so also over $G^*(B)$. Thus the induced morphism $g$ on $W=\operatorname{Spec}(B)$ is finite and surjective. Write $x_i$ also for its pullback to $W$.

For any prime divisor $E$ on $W$, $g(E)$ is again a prime divisor. Conversely any prime divisor is the image of at least one such divisor, by lying over and preservation of dimension under finite maps. At a prime divisor $E$ the order of the proposed equality gives
$$
 e_E\operatorname{ord}_{g(E)}D
 =\operatorname{ord}_E D+\operatorname{ord}_E P,\qquad e_E\ge1.
$$
Indeed the local homomorphism of discrete valuation rings sends a uniformizer to an element of positive order $e_E$ and units to units. The term $\operatorname{ord}_E P$ is nonnegative since $P$ is regular.

Each pole divisor of $D$ has a preimage divisor, and every such preimage is again a pole divisor by the displayed equality. Since a nonzero rational function has only finitely many pole divisors, $g$ permutes them. In particular a divisor on which $x_i=0$ cannot be a pole divisor, for its successive images lie in the pairwise distinct fibers $x_i=G_i^{\circ n}(0)$.

It remains to verify the existence of this fiber in the **affine** variety. The coordinate is transcendental over $\mathbb Q$ by nonconstancy in the sense of a dominant projection. Equivalently, the projection $W\to\mathbb A^1$ has dense image. After base extension to $\overline{\mathbb Q}$ the image on geometric points is cofinite by constructibility. If it missed $0$, it would miss every iterated preimage of $0$ under $G_i$, since $g$ maps $W$ into itself. There are infinitely many such points, because each depth has a preimage and distinct depths are disjoint by nonperiodicity of $0$. Hence $x_i$ is a nonzero nonunit in $B$. By the principal ideal theorem a minimal prime over $(x_i)$ defines a prime divisor $E$ with $x_i=0$.

At this $E$, $D$ has no pole and $P$ has positive order. The displayed equality therefore forces $D$ to have positive order at $g(E)$, and successively at $g^{\circ n}(E)$ for all $n\ge1$. These are infinitely many distinct prime divisors, a contradiction. $\square$

## Application to compressed chains

For an integer $e\ge2$ and an integer $j\ge1$ write
$$
 f_{e,j}(t)=1+\frac{t^e-1}{2^j}.
$$
If $p=f_{e,j}(q)$ then a chain of length $j$ starting at $2p-1$ and ending at $q^e$ contributes $2^j p/q^e$ to the product of the abundance factors $1+1/x$. This follows by multiplying those factors at $x=1+2^k(p-1)$ for $1\le k\le j$.

For each coordinate $i$ let $F_{i,0}(t)=t$ and $F_{i,h}=f_{e_{i,h},j_{i,h}}\circ F_{i,h-1}$ for $1\le h\le l_i$. Put $G_i=F_{i,l_i}$, allowing $l_i=0$, and define
$$
 J=\sum_{i,h}j_{i,h},\qquad
 U(x)=\prod_i x_i,\qquad
 Q(x)=2^{-J}\prod_i\prod_{h=1}^{l_i}
 F_{i,h-1}(x_i)^{e_{i,h}-1}.
$$
The reciprocal of the total contribution is
$$
 B_0(x)=\prod_i\prod_{h=1}^{l_i}
 \frac{F_{i,h-1}(x_i)^{e_{i,h}}}{2^{j_{i,h}}F_{i,h}(x_i)}
 =\frac{U(x)}{U(G(x))}Q(x).
$$
Assume these factors are nonzero in $\mathbb Q(V)$ and some coordinate $x_i$ with $l_i>0$ has dominant projection. Then $Q$ is divisible by $x_i$. Moreover $G_i^{\circ n}(0)$ are pairwise distinct. The first elementary map sends $0$ to $(2^j-1)/2^j$ of strictly negative $2$-adic valuation. For any $v_2(t)<0$ the next elementary map gives valuation $e v_2(t)-j<v_2(t)$. A putative relation
$$
 C\circ G=C B_0^d,\qquad C\in\mathbb Q(V)^\times,\quad d\ge1,
$$
would give the forbidden equality with $D=C U^d$ and $P=Q^d$. This works even if the other coordinates are stationary or the degrees of the component maps differ.

## Background references

- The Stacks Project, [Normalization of schemes](https://stacks.math.columbia.edu/tag/035E) and [Divisors](https://stacks.math.columbia.edu/tag/0BE0).
- The Stacks Project, [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K).
