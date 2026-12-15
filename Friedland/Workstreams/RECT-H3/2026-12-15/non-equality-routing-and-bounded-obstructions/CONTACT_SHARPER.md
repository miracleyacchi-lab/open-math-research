## Sharper all-format conclusion at the same threshold: $9p>8k$

This is an optional strengthening of the $6p\ge5k$ conclusion. Retain the local contact-shadow lemma, and the macro estimate $(2k+\lambda)r<4(p-1)(N-p)/5+pc$ for $p\ge211$ and $p<c$. Suppose $9p\le8k$. Then $p<c$ and $c<L$ by $p>k$ in the other regime.

First $b<3a/2$: otherwise $r/N\ge b/(a+2b)\ge3/8$, whereas the macro estimate gives
$$
 27p/32\le 2kr/N<4p/5+2p/(k+1),
$$
impossible. Also $a<7p/3$. Indeed the earlier incidence bound $2kr<p[k(a+b-k)+c-p]$ gives
$$
 \frac23 <\frac pa\left(1+\frac{a-k}b+\frac2k\right)
 \le \frac pa\left(2-\frac ka+\frac2k\right).
$$
The last expression decreases for $a\ge k$ and decreases with $k$ at fixed $a$. If $a\ge7p/3$, replace $k$ first by $9p/8$ and then $a$ by $7p/3$ to get at most
$\tfrac37(2-\tfrac{27}{56}+\tfrac{16}{9p})<2/3$. Consequently $N<49p^2/6$.

Now $g_\rho(n)+(p-\rho)r\ge(p+3)n/4$ with $n=N-p$:
* If $\rho\ge5p/8$, use degree three since $\rho^3/6\ge125p^3/3072>49p^2/6$.
* If $p/3\le\rho<5p/8$, use degree four since $\rho^4/24\ge p^4/1944>49p^2/6$.
* If $p/4\le\rho<p/3$, use degree five since $\rho^5/120\ge p^5/122880>49p^2/6$.
* If $\rho<p/4$, use $g_\rho(n)\ge n$.

In each line substitute the corresponding normalized growth bound and $r\ge n/3$. Hence $2kr<3(p-1)(N-p)/4+pc$. Again $2kx/(L+x)-px/N$ is concave on $[b+1,L]$. At $x=b+1$ we have
$$
 \frac{2k(b+1)}{L+b+1}-\frac{p(b+1)}{ab}
 \ \ge\ \frac{2k(b+1)}{3b-1}-\frac{p(b+1)}{ab}
 \ >\ \frac{2k}3+\frac{8k}{9b}-\frac pk
 \ >\ \frac34p+\frac27-\frac89 >\frac34(p-1)
$$
since $b<7p/2$. At $x=L$ the value is at least $k-2p/(k+1)>3(p-1)/4$. This contradicts the shadow bound and proves $9p>8k$ at every $p\ge211$.
