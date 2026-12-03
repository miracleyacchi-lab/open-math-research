# Even five-exponents force large direct-child products to carry the charge

## Setting and prior results

Use the exact positive FiveSupport balance (E) in the [two-source report](../two-source-cap-20261203/README.md). Its even branch has $e=bv$, with $b\in\{2,4\}$ and $v$ odd. The nonbase ordinary roots of the five-source are distinct primes $p\mid 5^e+1$. They have $p+1=2\cdot5^{w_p}J_p$ because the dyadic part of the order of 5 is at least 4. Here $J_p$ is the product of immediate ordinary children; the $J_p$ are pairwise coprime by unique ordinary supply. Set $M_5=\prod_p J_p$ and $L=\ln M_5$, with natural logarithms throughout. Charge means the integer $w_p=v_5(p+1)$. All asymptotic statements are implications along putative exact solutions with $e\to\infty$. The estimates concerning small children below do not assume an upper bound on $M_5$.

**Small-child theorem.** For every fixed $\epsilon>0$,

$$
\sum_{\substack{p\ {\rm nonbase\ five\ root}\\J_p\le e^{\,3/4-\epsilon}}} w_p=o(e). \tag{1}
$$

Thus the quantitative distinction is by size of each **actual child product**, not by how many children are allowed. Powers of $e$ denote powers of the integer exponent, not the exponential function.

For $w_p>0$, write $e=kw_p+r$, $0\le r<w_p$. Since $5^{w_p}(2J_p)\equiv1\bmod p$ and $5^e\equiv-1\bmod p$, the positive integer $(2J_p)^k+5^r$ is a multiple of $p$. Consequently $(2J_p)^k\ge 2\cdot5^{w_p}J_p-1-5^{w_p-1}>5^{w_p}$, and

$$
w_p^2< e\log_5(2J_p). \tag{2}
$$

**Leaves.** When $J_p=1$, $2\equiv5^{-w_p}\pmod p$ and $5^{2e}\equiv1\pmod p$. All such distinct primes divide $\gcd(2^{2e}-1,5^{2e}-1)$. Its logarithm is $o(e)$ by the Bugeaud–Corvaja–Zannier theorem for the multiplicatively independent integers 2 and 5. Since $5^{w_p}\le p$, leaves have total charge $o(e)$. This use of the common gcd was already recorded in the root-core research.

**Internal roots.** By monotonicity it is enough to prove (1) for $0<\epsilon<1/8$. Restrict to $w_p>0$, $1<J_p\le H=e^{3/4-\epsilon}$. Let $W=\sqrt{e\log_5(2H)}$ and $D=e^{1-\epsilon}$. By (2) all $w_p\le W$. Group the primes by $t=\operatorname{ord}_p(5)\mid 2e$. For $t\le D$, the product of the distinct primes in the group divides $5^t-1$, so the charge in all these groups is at most $D\tau(2e)$, which is $o(e)$ by the standard divisor bound $\tau(m)=m^{o(1)}$.

For a group with $t>D$, put $d=t/\gcd(2,t)>D/2$. Lagrange's theorem gives $t\mid p-1=2(5^{w_p}J_p-1)$, so $5^{w_p}J_p\equiv1\bmod d$; when $5\mid d$ the positive-charge group is empty. Let $N_t$ be the group size after restricting to these internal roots. Each unordered pair $i<j$ yields an integer product $J_iJ_j\le H^2$. These products are all distinct: each $J_i>1$ has a prime factor belonging to none of the other $J$'s. For a fixed sum $s=w_i+w_j$, all these products lie in just one residue class $5^{-s}\bmod d$. Hence

$$
\binom{N_t}{2}\le (2W+1)(1+2H^2/D).
$$

Since $W=e^{1/2+o(1)}$ and $H^2/D=e^{1/2-\epsilon}$, this gives $N_t\le e^{1/2-\epsilon/2+o(1)}$. Summing $WN_t$ over at most $\tau(2e)=e^{o(1)}$ groups gives $o(e)$. This proves (1). Pairing roots from unrelated order classes would give no common modulus; the divisor count is why grouping costs only a subpower.

## Consequences for the two-source budget

Let $s$ be the number of nonbase five-roots, and let $B$ be their strict descendants. With the fixed base constants $H_0,W_0$ of the prior report, put $H_B=\sum_{p\in B}v_2(p+1)$, $W_B=\sum_{p\in B}v_5(p+1)$. The inherited identities give $Y=H_0+s+H_B$, $Y=\lfloor X\log_2 5\rfloor$ and $H_B\ln2+W_B\ln5=L+\ln F(B)$ where $1\le F(B)<2$. Therefore

$$
L=(X+W_B)\ln5-s\ln2+O(1). \tag{3}
$$

The leaf count is $O(\sqrt e)$ because distinct leaf labels have distinct $w_p$ and (2) bounds their largest charge. Internal root count is $O(L/\ln(L+2))$ as their pairwise coprime $J_p>1$ have product $\exp(L)$ and each requires a distinct prime. The prior effective estimate $L\ge\frac14\sqrt{e\ln e}$ for all $e\ge65536$ now gives $s=o(L)$. In particular $(X+W_B)\ln5/L\to1$. When $L=o(e)$, this gives $X+W_B=o(e)$; since $e=X+W_0+W_B+\sum_p w_p$, total root charge is $(1-o(1))e$. By (1) the roots with $J_p>e^{3/4-\epsilon}$ alone carry $(1-o(1))e$.

Let $r$ count these latter positive-charge roots. Then $r\le L/((3/4-\epsilon)\ln e)$ and by Cauchy–Schwarz and (2),

$$
(1-o(1))e^2\le \frac{e}{\ln5}\,r(L+r\ln2).
$$

Thus along any sequence with $L=o(e)$ we have $\liminf L/\sqrt{e\ln e}\ge\sqrt{(3/4-\epsilon)\ln5}$. For any subsequence with $L/\sqrt{e\ln e}$ bounded we have $L=o(e)$, so letting $\epsilon\downarrow0$ proves the unrestricted even-branch assertion

$$
\liminf_{e\to\infty}\frac{\ln M_5}{\sqrt{e\ln e}}\ge\sqrt{\tfrac34\ln5}. \tag{4}
$$

This strengthens the coefficient in the asymptotic estimate; the earlier bound with coefficient $1/4$ retains its explicit numerical starting exponent. Equations (1)–(4) supply no absolute upper bound on either exponent.

**References.** The definition of $M_5$, fixed base trees and exact cancellation identities are in the [two-source report](../two-source-cap-20261203/README.md). For the logarithm of the gcd of $a^n-1,b^n-1$, see Bugeaud, Corvaja and Zannier, *An upper bound for the G.C.D. of $a^n-1$ and $b^n-1$*, Math. Z. 243 (2003), 79–84. [DOI](https://doi.org/10.1007/s00209-002-0449-z).

## Positive charge for either parity, and a large prime divisor of the exponent

The small-child conclusion (1) holds for odd $e$ as well. In fact each positive-charge ordinary five-root has $p\equiv-1\bmod5$, so quadratic reciprocity gives $(5/p)=(p/5)=1$. The order of 5 modulo $p$ is even since $5^e\equiv-1\pmod p$. It divides $(p-1)/2$, hence $p\equiv1\bmod4$. This gives $v_2(p+1)=1$ and the same representation $p+1=2\cdot5^{w_p}J_p$ used throughout the proof of (1). Zero-charge roots need no estimate here. The odd five-source has fixed base root 3.

For both parities the forest gives $e-X=W_0+W_B+\sum_p w_p$, and $W_B\ln5\le L+O(1)$ by the product identity below the roots. Along any subsequence where $L/\sqrt{e\ln e}$ is bounded, $W_B=o(e)$. Thus the charge on $J_p>e^{3/4-\epsilon}$ is $(1-X/e)e+o(e)$. Applying the same Cauchy bound, dividing by $e$ and then taking $\epsilon\downarrow0$ gives, on the whole domain,

$$
\liminf_{e\to\infty}
\left[
\frac{\ln M_5}{\sqrt{e\ln e}}
-\sqrt{\tfrac34\ln5}\left(1-\frac Xe\right)
\right]\ge0. \tag{5}
$$

Both sides use the same sequence of solutions; no limit of $X/e$ is assumed.

There is a further result when $e$ has a large prime factor. Fix $\gamma>0$ and suppose $q\mid e$ is prime with $q\ge e^\gamma$. For every fixed $0<\epsilon<1$ we have

$$
\sum_{J_p\le q^{\,1-\epsilon}}w_p=o(e). \tag{6}
$$

The estimate is uniform over choices of $q$ satisfying this condition. Omit the leaves using the previous common gcd estimate. Roots for which $q\nmid\operatorname{ord}_p(5)$ divide $5^{2e/q}-1$, so together carry $O(e/q)=o(e)$ charge. For the other roots, $q\mid(p-1)/2$ once $q>5$. Each $J_p>1$ is a distinct integer and $J_p\equiv 5^{-w_p}\pmod q$. Take $H=\lfloor q^{1-\epsilon}\rfloor<q$, $W=\sqrt{e\log_5(2q)}$, $m=\min(\lfloor W\rfloor,\operatorname{ord}_q(5))$ and $\theta=5^{-1}\bmod q$. The roots with $1<J_p\le H$ inject into the elements of $\{\theta,\ldots,\theta^m\}$ having least positive representative at most $H$. Indeed these are the possible residues for $1\le w_p\le W$, even when the exponents run through multiple full periods.

If $m\le q^{1/4}$ their charge is at most $Wq^{1/4}=o(e)$ because $q\le e$. Otherwise apply Bourgain's incomplete geometric-progression estimate (Theorem 2.1) with fixed exponent $1/5$. For some $\delta>0$, uniformly in $a\not\equiv0\bmod q$,
$\left|\sum_{j=1}^m\exp(2\pi i a\theta^j/q)\right|\ll m q^{-\delta}$.
Fourier expanding the indicator of $[1,H]$ modulo $q$ gives an upper bound $mH/q+O(mq^{-\delta}\ln q)$ for the number of hits. The normalized Fourier coefficients at frequencies $a\ne0$ have absolute value at most $O(1/\min(a,q-a))$ by the geometric-sum formula. As $m\le W$, multiplying by $W$ gives total charge $O(e\ln(e)(q^{-\epsilon}+q^{-\delta}\ln q))=o(e)$, proving (6). Composite moduli are not used in this estimate.

In (5) one may consequently replace $3/4$ by $\max(3/4,\gamma)$ along these sequences. In (4) the same replacement applies to even $e$. For $e=2q$ or $4q$ with $q$ prime, take each fixed $\gamma<1$ and then let $\gamma\uparrow1$. The coefficient becomes $\sqrt{\ln5}$ in this case. The lower bound and its numerical starting point are distinct questions; the argument here gives no numerical threshold.

Reference: J. Bourgain, *New bounds on exponential sums related to the Diffie–Hellman distributions*, Comptes Rendus Mathématique 338 (2004), 825–830, Theorem 2.1, p. 828. [Journal](https://doi.org/10.1016/j.crma.2004.03.027).
