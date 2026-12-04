# Almost all logarithmic supply from a high exponent escapes beyond its exponent

Let $p$ be **any varying prime**, $t$ a positive exponent, and $m_q=v_q(p^t+1)$. Throughout, logs are natural. Write $f(x)=\log x/\log\log x$ for $x\ge 4$, and set $f(x)=0$ for $x<4$. For each fixed $0<\kappa<1/104$ and $t\to\infty$, uniformly in $p$,
$$
 \sum_{q>2t\exp(\kappa f(2t))}m_q\log q = (1-o_\kappa(1))\log(p^t+1).                         \tag{1}
$$
This controls the mass of the **whole** primary successor, including composite $t$ with many divisors. Moreover, with a constant depending only on $\kappa$,
$$
 \sum_q m_q(\log q)^2\ \ge\ t\log p\,[\log(2t)+\kappa f(2t)-O_\kappa(1)].                    \tag{2}
$$
In (1), the exceptional *fraction* can for instance be bounded by $O_\kappa((\log\log(2t))^2/\log(2t))$ for all sufficiently large $t$. These estimates do not use perfection.

## Full-order packets

We use C. L. Stewart, *On divisors of Lucas and Lehmer numbers*, Acta Math. 211 (2013), [Theorems 1.1–1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf), particularly equation (1.9). The threshold of (1.9) depends only on the number of distinct prime factors of the product of its two bases. For the integer pair $(p,1)$ this number is **always one**, including $p=2$. For $n\ge2$ and every sufficiently large prime $q\nmid p$,
$$v_q(p^n-1)<q\exp(-f(q)/52)\log p+v_q(n).$$
A fixed-base result with uncontrolled dependence on $p$ would not establish the uniformity here.

Write $t=2^j u$ with $u$ odd. The rows split exactly as $p^t+1=\prod_{d\mid u}\Phi_{2b}(p)$ where $b=2^j d$. For $n=2b$,
$$ \left|\log\Phi_n(p)-\varphi(n)\log p\right|\le 2/(p-1). $$
Indeed apply Möbius inversion to $p^d-1$; the absolute errors are bounded by $\sum_{d\ge1}-\log(1-p^{-d})\le 2\sum_{d\ge1}p^{-d}=2/(p-1)$.

For an odd $q\mid p^t+1$ let $2b_0=\operatorname{ord}_q(p)$. Then $b_0\mid t$ with $t/b_0$ odd. Every copy of $q$ in $p^{b_0}+1$ occurs in $\Phi_{2b_0}(p)$ by minimality of the order. The total multiplicity in $p^t+1$ exceeds this by exactly $v_q(t)$ by odd-prime lifting, since $q\nmid 2b_0$. The product of all imprimitive odd arrivals is consequently at most $t$. For odd $p$ and even $t$ there is just one copy of 2, and for odd $p$ and odd $t$ every copy of 2 occurs in $\Phi_2(p)$, where it meets the baseline target size $2b=2$. Thus in lower moment bounds the total mass failing $\log q\ge\log(2b)$ is at most $\log(2t)$. In statements about large packets $n>2$, the total mass of all nonprimitive factors across them is likewise at most $\log(2t)$.

Fix $0<k<1/104$, $n=2b$, and $L=n\exp(k f(n))$. A prime of order $n$ satisfies $q\equiv1\pmod n$. There are at most $L/n$ such integers at most $L$. Since $q>n$, $q\nmid n$, and $f$ is increasing for large arguments, (1.9) bounds the total log mass of these primes within $\Phi_n(p)$ by
$$ (L/n)\ L \exp(-f(n)/52)\log L\,\log p
   = n\log p\exp\{-(1/52-2k+o(1))f(n)\}.                          \tag{3} $$
As $\varphi(n)\gg n/\log\log(3n)$, this is $o(\varphi(n)\log p)$ with an exponentially decaying bound in $f(n)$ for the fraction. This is a mass form of the greatest-prime-factor estimate, not an inference from just one prime's existence.

## The whole successor

With weights $\varphi(2b)/t$ on these packets we have $\sum\varphi(2b)=t$ and the **exact mean lost logarithm**
$$
 J(t)=\sum_b\frac{\varphi(2b)}t\log(t/b)
   =\sum_{\ell^v\parallel u}\frac{1-\ell^{-v}}{\ell-1}\log\ell
   \le\log\log(3t)+O(1).                                               \tag{4}
$$
Here $\varphi(2b)=2^j\varphi(d)$. The local probability of a missing factor $\ell^i$ in $u/d$ equals $\ell^{-i}$ for $1\le i\le v$, by summing $\varphi(\ell^h)$ up to $h=v-i$. For the upper bound split at $\ell=\log(3t)$, apply [Mertens’ first theorem](https://www.ma.ic.ac.uk/~bin06/M34PM16-Analytic-Number-Theory/m3pm16l13.pdf) to the first part, and bound the second by $\log t/(\log(3t)-1)$.

Choose $\kappa<k<1/104$ and $0<\epsilon<(k-\kappa)/3$. The total weight of packets with $\log(t/b)>\epsilon f(2t)$ is at most $J(t)/(\epsilon f(2t))$, by Markov's inequality. On the remaining packets $n=2b$ tends uniformly to infinity, $f(2b)=(1-o(1))f(2t)$ and $2b\exp(k f(2b))>2t\exp(\kappa f(2t))$. Use (3), the total imprimitive loss $\le\log(2t)$, and the packet normalization error $O(\tau(u)/(p-1))$ to get (1) and its stated error (use $\tau(u)\le2\sqrt t$).

For (2) keep the baseline $\log(2b)$ on **every** factor except for the imprimitive loss already bounded. The baseline contributes at least
$$t\log p\,[\log(2t)-J(t)]- [2\tau(u)/(p-1)+\log(2t)]\log(2t).$$
On packets with $\log(t/b)\le\epsilon f(2t)$, all but $o(1)$ of total row mass in aggregate gains at least $k f(2b)$ on top of its own packet baseline, by (3). Therefore the extra moment is at least $(k-o(1))f(2t)t\log p$. Since $J(t)=o(f(2t))$ this proves (2) for large $t$ with the desired $\kappa$; the bounded range is absorbed uniformly into the constant.

## Consequences for genuinely closed support

Let $n$ be unitary perfect with support $S$ and $t_p=v_p(n)$, including $p=2$. Exact incoming multiplicity at $q$ is $t_q+\mathbf1_{q=2}$. Summing (2) gives the absolute support inequality
$$
 \boxed{\sum_{p\in S}t_p\log p\left[\log\frac{2t_p}{p}+\kappa f(2t_p)\right]
              \ \ll_\kappa \log n.}                                      \tag{5}
$$
The one extra $\log^2 2$ in target capacity is absorbed since $n\ge2$. No large primitive targets are presumed distinct across source bases. A version with fully explicit error, independent of Stewart's cutoff, follows from the packet baseline alone:
$$
 \sum_{p\in S}t_p\log p\,[\log(2t_p/p)-J(t_p)]\le(\log2)^2+
 \sum_{p\in S}\left[2\tau(\operatorname{oddpart}(t_p))/(p-1)+\log(2t_p)\right]\log(2t_p).
$$
Each summand on the right is at most $12t_p$, since $\tau(t)\le 2\sqrt t$ and $\log(2t)\le2\sqrt t$. For a common threshold $T\to\infty$, (1) similarly gives
$$
 \sum_{q>2T\exp(\kappa f(2T)),\ q\in S}t_q\log q
 \ge (1-o_\kappa(1))\sum_{p\in S:\ t_p\ge T}t_p\log p .               \tag{6}
$$
Threshold uniformity follows by taking the supremum of the row errors for $t\ge T$. These cuts constrain collective capacity even if a single target is reused by multiple primitive sources.

For any fixed $\eta>0$ there are only finitely many genuine solutions with $\max_{p\mid n}t_p\ge\eta P$, $P=\max S$. Indeed for unbounded maximal exponent the largest occupied prime exceeds $2t\exp(\kappa f(2t))>t/\eta$. Bounded $t$ in this subclass bounds $P$, and then all inputs are bounded. Stewart's Theorem 1.1 alone already suffices for this special finiteness conclusion. Consequently the near-maximal-exponent regime cannot be an unbounded counterexample. We have not computed its effective cutoff. See also [the cutoff and inverse bound](STEWART_CUTOFF.md).

Combine (6) with the [harmonic concentration of heavy repeated bases](../joint-budgets-20261204/REPEATED_MASS.md) and its [dyadic progression version](../joint-budgets-20261204/DYADIC_EXPONENT_DENSITY.md). If $R$ is the least repeated odd base, fix $B>0$ and an integer $v\ge1$. For repeated $p$ with more than $p^B$ distinct singleton leaf suppliers and $2^v\mid t_p$, one has $t_p>p^B\ge R^B$. Every odd divisor of $p^{t_p}+1$ has order with 2-adic valuation $1+v_2(t_p)$, hence equals $1\bmod 2^{v+1}$. Applying (6) rowwise shows that as $R\to\infty$ the primes $q\equiv1\bmod 2^{v+1}$ above $2R^B\exp(\kappa f(2R^B))$ must provide at least $(1-o(1))$ times the **total** log mass $\sum t_p\log p$ of this class. The cited earlier theorem ensures harmonic mass $\gg_{B,v}\log R$ of these source bases and at least $\exp(R^{c_{B,v}})$ distinct ones; choosing a single largest recipient for each would not prove the present mass inequality. It remains possible for much of the compensating mass to be held by much larger bases with smaller exponents, including singletons. A growing $P$ alongside sublinear exponents is compatible with these cuts.

[Integer replay of packet assignments, cumulative cuts and known controls](verify_order_mass.py).
