# An exact multiplicative cut through two successive source rows

Take an integer base $b\ge2$, positive exponent $t$, and a nonempty set $J$ of odd primes dividing $t$. Write $m_r=r^{v_r(t)}$, $u_I=t/\prod_{r\in I}m_r$ and
$$K(b,t;J)=\frac{b^t+1}{\operatorname{lcm}_{r\in J}(b^{u_{\{r\}}}+1)},\qquad
 K^\circ=\frac{K}{\prod_{r\in J}r^{v_r(K)}}.$$
These are positive integers. Every prime $q\mid K$ satisfies, simultaneously for all $r\in J$, either $q=r$ or $q\equiv1\pmod r$. In particular
$$ \gcd(q^s+1,\prod_{r\in J}r)=1\quad\text{for every }s\ge1.$$
Thus this exact part of a source can never supply a target in $J$ in the *following* step, irrespective of the exponent assigned to the intermediate prime. Moreover $v_r(K)\le v_r(t)$ for $r\in J$, and every $q\mid K^\circ$ is $1\bmod 2^{1+v_2(t)}\prod_{r\in J}r$. There is a uniform two-sided estimate without a divisor-count error:
$$\left|\log K-t\log b\prod_{r\in J}(1-m_r^{-1})\right|\le\frac1{b-1}.$$

**Proof.** All $t/u_I$ are odd. The gcd of any family of $b^{u_{\{r\}}}+1$ is $b^{u_I}+1$ over that family $I$. This is the usual Euclidean gcd identity for powers with equal binary valuations of their indices. To see it directly, reduce modulo the gcd, use that $b$ is invertible, and write the gcd of the exponents as an integer linear combination of them. After dividing by that gcd, all exponents are odd so the coefficient sum is odd. The reverse divisibility holds by the odd-quotient factorization. The maximum of the valuations of a finite family equals the alternating sum of all nonempty subset minima. Hence
$$K=\prod_{I\subseteq J}(b^{u_I}+1)^{(-1)^{|I|}}.$$
The signed main terms $u_I\log b$ sum to the indicated product. The indices $u_I$ are distinct. The total absolute error is bounded by $\sum_{j\ge1}\log(1+b^{-j})\le1/(b-1)$.

For odd $q\mid b^t+1$, the order of $b$ mod $q$ is $2h$ with $h\mid t$ and $t/h$ odd. If $r\nmid(q-1)$ then $r\nmid h$, so $q\mid b^{u_{\{r\}}}+1$. Odd-prime LTE shows that the valuation gained by passing from that row to $b^t+1$ is $v_q(m_r)$, zero unless $q=r$. This establishes both the congruences and the bound on $v_r(K)$. If $b$ is odd its dyadic valuation at the two indices is identical because the quotient is odd; thus 2 never divides $K$. The order at each remaining odd prime has dyadic valuation exactly $1+v_2(t)$.

**A cut for actual unitary perfect numbers.** Let $N$ be exact. Fix $J$, and take *any set of distinct* primary sources $b^{t_b}\parallel N$ with $J$ dividing the odd radical of each exponent (i.e. each $r\in J$ divides every $t_b$). Put $L=\prod_{r\in J}r$. All the $K^\circ(b,t_b;J)$ must fit into one common class of targets, namely
$$\prod_{b} K^\circ(b,t_b;J)\ \mid\!
       \prod_{q\mid N,\ q\equiv1\;(L)} q^{v_q(N)}.$$
Every target counted on the right is odd (since $L\ge3$) and its own successor sends zero copies to $J$. To prove the divisibility, use $K^\circ\mid b^{t_b}+1$ row by row and exact multiplicity at each odd target, even when several selected outputs share that prime. In particular their available log capacity is at least
$$\sum_b\left(t_b\log b\prod_{r\in J}(1-r^{-v_r(t_b)})-\log t_b-\frac1{b-1}\right).$$
By [the uniform high-exponent estimate](ORDER_MASS.md), for fixed $0<\kappa<1/104$, $t_b\ge T\to\infty$, even after requiring $q>2T\exp(\kappa\log(2T)/\log\log(2T))$, each summand retains its main term with a relative $1-o_\kappa(1)$ uniformly over $b$ and $J$. Indeed the discarded mass fraction on each original row is $O_\kappa((\log\log(2t_b))^2/\log(2t_b))$, whereas the selected fraction is $\ge\varphi(t_b)/t_b\gg1/\log\log(3t_b)$.

**A bound for actual returns from singleton children.** Fix any odd target $r$, whether or not it divides $t$, and write $u=t/r^{v_r(t)}$. If an odd singleton child $q\mid b^t+1$ supplies $r$ in the next step then $q\equiv-1\pmod r$. The preceding order argument forces $q\mid b^u+1$. Thus
$$\sum_{q\mid b^t+1,\ q\text{ odd singleton},\ r\mid q+1}v_r(q+1)
     \le \log_r(b^u+1).$$
For a self-return with $b=r$ one has the sharper integer bound $u-1$: for every included $q$, $r^{v_r(q+1)}\le(q+1)/2<q$, and the product of the distinct $q$ divides $(r^u+1)/2<r^u$. This also holds for an empty set. In H2 the five-source therefore receives at most $e/5^{v_5(e)}-1$ units from all its direct odd children. In any regular singleton chain $q\mapsto(q+1)/2$, membership in $1\bmod L$ is preserved until the chain ends. Long chains with general multipliers $2^h5^w$ do not obey this last invariance.

These constraints concern specified indices and two successive edges. They do not exclude receiving the same target after an additional intermediate row, or from other primary sources. [Reproducible checks](verify_support_cuts.py).
