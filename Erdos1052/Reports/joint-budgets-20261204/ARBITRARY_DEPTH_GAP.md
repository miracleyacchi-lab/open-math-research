# Square-root losses from half the source exponent at arbitrary depth

Let $Y=\lambda^t+1$ with $\lambda\in\{2,5\}$. Form its ordinary closure by taking the prime factors other than 2 and 5 from $Y$ and recursively from $p+1$ at each visited prime $p$. Factors may repeat and paths may intersect. For any visited $p$, write $u=v_\lambda(p+1)$ and $n=t-u$. At sufficiently large $n$ one has the uniform bounds
$$
\begin{aligned}
 \lambda=2:&\qquad t-2u\ge \sqrt{n}-O(1),\\
 \lambda=5:&\qquad t-2u\gg \sqrt{n/\log(2n)} .
\end{aligned}                                                       \tag{1}
$$
The binary inequality is elementary. The five-source inequality uses one application of Yu's two-logarithm estimate at the fixed prime 2. Thus even an ordinary descendant several branching levels from its source cannot absorb half its source exponent up to a logarithmic error. Neither assertion requires a hypothesis about the two-source budget. The constants are effective. These are restrictions on individual charges and alone do not bound a full profile in which many charges are small.

Bounded $u$ satisfies (1) directly. It suffices to suppose $x=\lambda^u\ge5$, and $t\ge7$ for $\lambda=2$. The [elementary strict half-exponent theorem](ANCESTOR_BOUND.md) gives $d=t-2u\ge1$. Put $Q=\lambda^d$, $n=t-u$, and $A=(p+1)/x$, so $\lambda\nmid A$.

## Propagating an integer divisibility invariant along the entire path

Choose any path from a prime divisor of $Y$ down to $p$. At each vertex $v$ along it write $Y=M_v v-K_v$. At the initial vertex $v_0$, $M_{v_0}=Y/v_0$ and $K_{v_0}=0$. For a step from $v$ to $z$ use the integer $c=(v+1)/z\ge2$. Then
$$
 M_z=cM_v,\qquad K_z=K_v+M_v,\qquad 0\le K_z<M_z.
$$
Denote the values at the final $p$ by $M,K$. Because $Y\equiv1\bmod x$ and $p\equiv-1\bmod x$, the integer $B=(M+K+1)/x$ is positive. Direct substitution gives
$$
 AM=Qx+B=\lambda^n+B,\qquad Bx\le2M,\qquad AB\le4Q.                \tag{2}
$$
For the last inequality use $AB\le2Q+2B/x$ and $Ax\ge5$. Both $A$ and $B$ can depend on the chosen vertex, and $B$ may depend on the path. At every ancestor there is a positive integer $R_v$ satisfying
$$
 Q(K_v+1)=R_v M_v-B^2.                                               \tag{3}
$$
At $p$ take $R_p=AB-Q$. It satisfies (3) by (2). Going backwards over a step with multiplier $c$ gives $R_v=cR_z-Q$. The identity itself proves positivity. In particular $M_{v_0}\mid Q+B^2$.

Define $z_v=(K_v+1)/M_v\in(0,1]$. When $M_v>2B^2$, equation (3) and positivity of $R_v$ imply $z_v\ge1/(2Q)$. For an incoming step from $v$ to $v'$ one has $c=(1+z_v)/z_{v'}$. Hence every step entering an $M_{v'}>2B^2$ has $c\le4Q$. The $M_v$ increase along the path. If $M_{v_0}\le2B^2$, the last value at most $2B^2$ accounts for the entire initial product. If $M_{v_0}>2B^2$, the divisibility at the root instead gives $M_{v_0}\le Q+B^2<2Q$. All subsequent multipliers in either case are at most $4Q$. Finally $A\le4Q$ by (2). We have proved the cutoff
$$
 \boxed{\quad
  \prod_{\substack{\ell^j\parallel\lambda^n+B\\\ell>4Q}}\ell^j\le 2B^2.
 \quad}                                                              \tag{4}
$$
This bound involves the product of the large-prime part, including multiplicity, regardless of the number of edges, the off-path branching or repeated factors.

## Path length, local accumulation and the square-root gaps

Let $j$ count the ordinary-to-ordinary steps from $v_0$ to $p$. The same initial-cofactor bound in the proof of (4) gives
$$
 \lambda^n<AM\le4Q\max(2B^2,2Q)(4Q)^j,
 \qquad n\ll(d+1)(j+1).                                           \tag{5}
$$
More precisely $A\max(2B^2,2Q)\le32Q^2$ since $AB,A,B\le4Q$. Therefore $\lambda^n\le32\cdot4^j Q^{j+2}$, or
$$
 u\le \frac{j+1}{2j+3}\,t
        +\frac{\log_\lambda 32+j\log_\lambda 4}{2j+3}.
$$
A direct source prime has $u\le t/3+O(1)$, and after one ordinary edge one has $u\le2t/5+O(1)$. The additive constant is uniform in the depth, and the bound allows branching at each traversed prime.

For a direct source prime there is the sharp integer conclusion $3u+1\le t$ throughout the eligible ranges. Indeed $K=0$, and $Y=(Ax-1)(Bx-1)$, hence $z=(A+B)/x=AB-Q$ is a positive integer. As $(A-1)(B-1)\ge0$, one has $Q\ge(x-1)z-1\ge x-2$. The power $Q$ of $\lambda$ therefore satisfies $Q\ge x$, since $x\ge5$. If $Q=x$, the identity $(A-1)(B-1)=x+1-(x-1)z$ forces $z=1$, hence $(A-1)(B-1)=2$, $\{A,B\}=\{2,3\}$ and $x=A+B=5$. The endpoint $Ax-1$ would be 9 or 14. This excludes equality and proves the assertion. The [Lean certificate](DirectSourceThird.lean) proves the normalized complementary-factor inequality and its natural-number source specialization for any integer base at least two, subject to the elementary input $t=2u+d$, $d\ge0$. It uses only the standard library and verifies the prime-root step by excluding the two possible composites.

Every step multiplier is even. Moreover $M_0=Y/v_0$ is coprime to $\lambda$, and removing the ordinary child label from $v+1$ leaves its $\lambda$-valuation unchanged. Since $B\le4Q<Qx=\lambda^n$, equation (2) yields the path identity
$$
 v_\lambda(B)=v_\lambda(M)
    =\sum_{v\text{ strictly above }p\text{ on this path}}v_\lambda(v+1). \tag{6}
$$
For $\lambda=2$, the estimate in (2) actually gives $AB<4Q$, using $Ax\ge5$. Thus $B<2^{d+2}$ and (6) gives $j\le v_2(B)\le d+1$. For $\lambda=5$, the even integer $A$ satisfies $Ax\ge10$, giving $AB\le(5/2)Q$ and $B\le(5/4)Q<5^{d+1}$. Hence any path ending at positive $u$ satisfies
$$
 2u+\sum_{v\text{ strictly above }p}v_\lambda(v+1)
 \le
 \begin{cases}t+1,&\lambda=2,\\t,&\lambda=5.\end{cases}             \tag{7}
$$
The stated binary range $x\ge5$, $t\ge7$ applies to (7). On the binary path use the looser $j\le d+2$, $A\le4Q$, and $\max(2B^2,2Q)\le2(4Q)^2$ in (5). This gives explicitly
$$
 n\le 1+3(d+2)+(d+2)^2=d^2+7d+11.
$$
In particular $d\ge (\sqrt{4n+5}-7)/2$; restricting the right side to its large-$n$ range proves the first bound in (1).

For the five-source path $A,M$ are even since $A=(p+1)/5^u$ and $M_0=Y/v_0$ are even. Thus $B=AM-5^n$ is odd, and
$$
 j\le v_2(M)\le v_2(5^n+B)\ll(1+\log B)\log(2n).                 \tag{8}
$$
The last step uses the rational two-logarithm inequality (9) below only at $\ell=2$. All hypotheses hold since $B$ is odd; the signed base is $-1/B$ and the resulting multiplicative expression is negative before subtracting 1. Equations (5) and (8) give the refined form
$$
 n\ll(d+1)(1+\log B)\log(2n).
$$
Since $B\le(5/4)5^d$, this proves the second bound in (1). Bounded $B$ in the five-source case implies $d\gg_B n/\log(2n)$, while bounded path length in either case gives $d\gg_j n$ directly from (5).

## Arbitrary odd repeated sources in an unrestricted unitary perfect number

Let $q$ be any odd prime and start from $q^t+1$. Stop at 2, $q$, and any additional chosen odd hubs; all vertices on the chosen path are odd and different from $q$. This includes every singleton in the source tree of any repeated odd prime of an actual unitary perfect number. Set $u=v_q(p+1)$ and assume $x=q^u\ge5$. Then
$$
 2u\le t,\qquad
 (1+t-2u)\log(2q)\gg
   \sqrt{\frac{t-u}{\log(2(t-u))}} .                              \tag{12}
$$
The implied constant is independent of $q,t$, other hubs and the path. In particular bounded integer loss $t-2u$ along any unbounded sequence of returning exponents forces $q\ge\exp(c\sqrt{(t-u)/\log(2(t-u))})$ for some positive $c$ depending only on that bound. At fixed depth $j$ the previous interpolation applies with $q$ replacing $\lambda$; for a direct source prime the exact conclusion is $3u+1\le t$.

Indeed $p\le(q^t+1)/2$ shows $u\le t$, so the elementary affine congruence at $p$ gives $x\mid M+K+1$ and $x\le 2M$. Since $q^t=M p-K-1\ge M(p-1)$ and the even integer $(p+1)/x$ is at least two, $q^t\ge x(x-1)>x^2/q$. Therefore $t\ge2u$ and $Q=q^{t-2u}$ is an integer even when the initial deficit vanishes. All determinant identities, the $4Q$ cutoff, (5), and the proof for direct primes require only $Q\ge1$ and $x\ge5$. The first equality of (6) still holds with $q$ replacing $\lambda$.

The $2$-adic estimate corresponding to (8) is now
$$
 j\le v_2(q^{t-u}+B)
 \ll \log(2q)(1+\log B)\log(2(t-u)).
$$
Only the height of the first rational base changes in Yu's bound at 2. Since $q\ge3$, the uniform path estimate from (5) gives $t-u\ll(1+t-2u)(j+1)$, and $B\le(5/4)q^{t-2u}$. This proves (12) for $t-u\ge3$; the remaining positive indices follow by enlarging the absolute constant. The condition $x\ge5$ removes only $q=3,u=1$ among positive odd-prime charges; (12) also holds directly in this bounded-$u$ case. The direct-root cube bound is asserted only in its stated $x\ge5$ range.

## A separate large-prime and height constraint

Since $B\le4Q< Qx=\lambda^n$, the $\lambda$-part of $\lambda^n+B$ is at most $B$. A prime $\ell\ne\lambda$ dividing $B$ does not divide $\lambda^n+B$. For every other prime divisor with $\ell\le4Q$, and $n\ge3$, the rational form of Yu's theorem gives
$$
 v_\ell(\lambda^n+B)\log\ell
   \ll (\ell/\log\ell)(1+\log B)\log n.                            \tag{9}
$$
Use the positive exponents $n,1$ with bases $\lambda,-1/B$; they are $\ell$-units and their indicated product is negative, so the linear form in the multiplicative version is nonzero. In degree one the ramification index and residue degree both equal one. The local factor in the published theorem is $\ell/\log\ell$ and the two height factors are bounded by absolute multiples of $1$ and $1+\log B$. The left-hand side is exactly the local logarithm of the inverse form. [Gherga and Siksek, *Efficient resolution of Thue–Mahler equations*, Theorem 5.4 of K. Yu and equation (24)](https://msp.org/ant/2025/19-4/ant-v19-n4-p02-s.pdf#page=19).

The elementary Chebyshev estimate $\pi(y)\ll y/\log(2y)$ implies $\sum_{\ell\le y}\ell/\log\ell\ll y^2/(\log(2y))^2$: separate the primes below $\sqrt y$ and above it. Taking logarithms in (4) and summing (9), we obtain
$$
 n\ll \log(2B)+
  \frac{Q^2(1+\log B)\log n}{(\log(2Q))^2}.                        \tag{10}
$$
As $B\le4Q$, this implies $\log Q\ge\frac14\log n$ for all sufficiently large $n$ (otherwise the right side is $O(\sqrt n\log n)$). If $\log B$ is at least a sufficiently small fixed multiple of $n$, the inequality $Q^2(1+\log B)\gg n\log n$ already follows from $4Q\ge B$. Otherwise absorb the first term in (10) into the left and substitute the lower bound on $\log Q$. Thus
$$
 Q^2(1+\log B)\gg n\log n.                                         \tag{11}
$$
If $Q\ge n$, then $Q^2\ge n$ directly; otherwise $1+\log B\ll\log n$, so (11) implies $Q^2\gg n$ also. This gives a separate restriction on the height $B$ and cutoff $4Q$. For bounded $B$, (11) gives the stronger $Q^2\gg_B n\log n$. All constants can be made numerical from (24) and effective Chebyshev bounds. No numerical crossover is asserted.

The unrestricted paths here extend beyond the earlier [five-source regular-path endpoint refinements](../supply-and-anchors-20261204/TIP_RESIDUE.md). An individual deficit in (1) leaves open the possible distribution of the other five- and two-charges across multiple branches.


[Exact controls](verify_width_and_gaps.py) checked every path in the binary closures at exponents 1 through 32 and 1122, and the five closures at exponents 1 through 20 and 43. The respective counts were 639 and 231 paths, including 153 and 41 eligible for the near-half determinant. The checks cover the large-prime product with multiplicity, the coefficient recurrence, the height and length restrictions, the exact valuation accumulation and the explicit binary bound. They also verify the defining identity for all five known unitary perfect numbers and the local inequalities for their source exponents. The asymptotic use of Yu rests on the cited theorem.

For the general odd-source extension the same program visited 97 paths over bases 3, 7, 11 and 13 at exponents 1 through 6, including seven eligible for the near-half invariant.
