# Exact shadow gain and exclusion of $c\ge L$ for every bounded span

Use the notation and saturation result of the [prior sweep](../all-equality-and-negative-transfer/BOUNDED_MACAULAY.md) and [saturation](BOUNDED_SATURATION.md). This argument only needs $k\ge4$. Keep $K=k(k+1)/2$, $\lambda=(2k+1)/3$, $d=\dim H\le K$, $B=K(S-\lambda)$.

## 1. A uniform gain

For $0\le t\le K$, the Macaulay function satisfies
$$
 M(k,t)-\tfrac{k+2}3 t\ \ge\ \frac{t(K-t)}{3k}.                     \tag{9}
$$
Indeed, at $t=K-\binom{s+1}2$ for $0\le s\le k$, lex quadratics omit precisely all quadratics in the last $s$ variables. Their shadow omits precisely the cubics therein, so the left side is $\binom{s+1}2(k-s)/3$, sufficient since $t\le k(k-s)$. Between this endpoint and the next, adding $j$ lex quadratics contributes $sj-\binom j2$ to the shadow. Thus the left side minus right side is concave in $j$ and nonnegative throughout.

For any $a,b$ one can improve (7) to
$$
 2kr+\nu \le B+(c-\lambda)d-\frac{d(K-d)}{3(k+3)}.                 \tag{10}
$$
To see this set $\Phi(t)=r_0(K-r_0)/[3(k+3)]$ for $r_0=t\bmod K$. This periodic function is subadditive (check the sums of residues below $K$, or use the complementary residues for sums above it). Its Lipschitz constant $K/[3(k+3)]$ is at most $q=(k-1)/6=\lambda-(k+1)/2$.

For the groups in (3) of the Macaulay note, with $n=k+1$, $N=N_{ij}$, $s=\min(k,u_i+v_j)$ and $\eta=N-1-s$, the slack in (3) is at least $\Phi(\eta)$. For $N\le n$ it is at least $q\eta$ by the exact formula. For $n\le N\le n^2$, peel the block of size $n$ or $n+K$ in the binomial growth. The gain at $s=k$ is at least $\Phi(N-n)$ by (9); reducing $s$ adds $q(k-s)$, sufficient by the Lipschitz bound. Finally $\sum\eta=2K-d-\Delta$ for $\Delta=\sum s-[k(S-2k)-k]\ge0$. The summation in (4) discarded a further $q\Delta$, so subadditivity and the Lipschitz bound give a total gain at least $\Phi(2K-d)$, as claimed.

## 2. All bounded obstructions satisfy $c<L$

By (5) and (7), $kr(1+\lambda/c)<B$ as in (8). Set $b'=S-k-1$. Then
$$
 c<C_*=\frac{B L-kab\lambda}{kab-B},\qquad
 C_*+\lambda=\frac{B}{T_*},\qquad
 T_*=\frac{kab-B}{L-\lambda}\ge K\frac{3b'-k-2}{3b'+k-4}.
$$
For $b'\ge k+2$ the last expression is at least $B/(L+\lambda)$ by cross-multiplication, so $c<L$. For $b'=k+1$, we have $a=b=k+1$, $C_*-L=2(k-1)/(2k+1)<1$. The only point left with $c\ge L$ is $c=L=2k$ in this balanced pair format.

Here there is only one leading group, $s=k$, $N=(k+1)^2-d$, so the stronger gain $d(K-d)/(3k)$ follows immediately from (9), since $M(k+1,N)=\binom{k+3}3+M(k,K-d)$. Using $\nu\ge\max(0,cd-kr)$, a necessary condition is
$$
 2kr-cd+\max(0,cd-kr)-K(2k+2-\lambda)+\lambda d+\frac{d(K-d)}{3k}\le0.
$$
The left side is decreasing up to $d=r/2$ and increasing afterwards on $0\le d\le K$ by its one-sided derivatives, since $c=2k$ and $\lambda>K/(3k)$. Its value there increases with $r$ for the relevant range $r/2\le K$. At $r=(k+1)^2/2$, a lower bound on the actual ceiling, this minimum is
$$
 \frac{(k-1)^3(k+1)}{48k}>0.
$$
This proves $c<L$, without any condition on $p$ or on whether $d>p$.
