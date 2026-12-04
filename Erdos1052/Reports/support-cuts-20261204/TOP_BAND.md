# Reverse support cuts: most target primes have no cheap prime-power supplier

Let $Y\ge3$ be real, $I=(Y/2,Y]$, and $1\le L\le\log Y$ with $Y$ sufficiently large. Across **all** prime powers $p^t\le LY$, with all primes $p$ allowed, one has the absolute upper bound
$$
 \sum_{r\in I\ {\rm prime}}\ \sum_{p^t\le LY}v_r(p^t+1)
 \ll \frac{LY}{(\log Y)^2}+\sqrt{LY}\log(2LY).                   \tag{1}
$$
This counts even and odd bases and every positive exponent. For $r\in I$ its square exceeds $LY+1$, so each incidence has multiplicity 1 and each row has at most one such target for large $Y$. There are $O(\sqrt{LY}\log(2LY))$ prime powers with exponent at least 2. For prime rows $p>2$ we must have $p=ur-1$ with $u$ even, $u\le 2L+2$. The two-prime upper-bound sieve gives
$$
 \#\{r\in I:r,ur-1\text{ prime}\}
 \ll \frac{Y}{(\log Y)^2}\prod_{\substack{s\mid u\\ s>2\ {\rm prime}}}\frac{s-1}{s-2}.
$$
Use the [uniform sieve for a prime and its linear image](../joint-budgets-20261204/REPEATED_MASS.md), with the two excluded residue classes at every odd prime not dividing $u$. The product averages to $O(1)$ over all $u\le U$: expand it over squarefree odd divisors and bound the mean by $\prod_{s>2}(1+1/[s(s-2)])<\infty$. Summing over $u$ proves (1).

In any **exact** solution, put $t_p=v_p(N)$. With $T(I)=\sum_{r\in I}t_r$ over primes and all $r\nmid N$ given exponent zero, (1) implies the incoming demand cut
$$
 T(I)\le
 \min\!\left\{\omega(N),\ C\left(\frac{LY}{(\log Y)^2}+\sqrt{LY}\log(2LY)\right)\right\}
 +\sum_{p^{t_p}>LY,\;p\mid N}\frac{\log(p^{t_p}+1)}{\log(Y/2)} .       \tag{2}
$$
It follows by summing the exact column budgets and bounding the high rows individually. This is valid at every internal scale $Y$, with no restriction relating $t_r$ to the parity of $r$. For example if $T(I)\ge\delta Y/\log Y$ for a fixed $\delta>0$ and unbounded $Y$, a positive fraction of those copies must come from sources with $p^{t_p}>c_\delta Y\log Y$ for small enough $c_\delta>0$. At the absolute top $Y=P=\max\operatorname{supp}N$ these can only be repeated prime powers (including the binary row); Stewart's uniform exponent estimate bounds the binary row's contribution by $o(P/\log P)$. The elementary $\omega(N)$ bound may already be stronger at that top since $\omega(N)\le a+2$ and the [Stewart ceiling](STEWART_CUTOFF.md) bounds $a$. Density here concerns valuation mass $T$, and no lower density of the top support follows from the theorem.

**Universal exceptional set.** For every $\eta>0$ there is a single set $E_\eta$ of primes with finite reciprocal sum such that each sufficiently large prime $r\notin E_\eta$, in every candidate, can only be supplied by a prime power
$$ p^t> r\,\log r/(\log\log r)^{1+\eta}. $$
For the dyadic interval $I$ in (1) take $L\asymp\log Y/(\log\log Y)^{1+\eta}$ with constant 2, and include in $E_\eta$ all the exceptional targets with a supplier below this threshold. Their reciprocal sum in that interval is $O_\eta(1/[\log Y(\log\log Y)^{1+\eta}]+Y^{-1/2}(\log Y)^2)$. Summing over dyadic $Y$ converges, with tail $O_\eta((\log\log Y)^{-\eta})$. This lower bound concerns the **smallest possible** supplying row, even for a first copy; no count of distinct providers is assumed. Actual supports can concentrate inside $E_\eta$, and a large repeated prime power may satisfy as many incoming budgets as its factorization permits.

**The largest prime and the missing parents in the fully closed sequence.** For the [new fully closed examples](FULLY_CLOSED_MESH.md), Stewart's theorem at index $2a$ for base 2 supplies a prime factor of $2^a+1$ larger than $2a\exp(\log(2a)/(104\log\log(2a)))$, which exceeds $B=O(a\log(2a))$ eventually. The maximum $P$ in the enlarged support is consequently an original binary root: all binary descendants are smaller than a root, and every added label is at most $B$. Thus the very largest prime is actually supplied from inside the support by the binary row.

Nevertheless a proportion $1-o(1)$ of **all** primes up to $B$ in the construction have zero incoming supply. Fix any $0<\epsilon<1$. The tail estimate (1) of FULLY_CLOSED_MESH applied at $\epsilon B$, with $\log D=O(B/\log B)$ and then arbitrarily large fixed $K$, shows $|U\cap[\epsilon B,B]|=o_\epsilon(B/\log B)$. These are the only primes in that interval that can receive supply from the binary source or from rows above $B$. Every other row has size at most $2B-1$ in the asymptotic construction. By (1) at finitely many dyadic scales with endpoint between $\epsilon B$ and $2B$, the number of additional targets in that interval receiving any supply is $O_\epsilon(B/\log^2 B)$. Thus only $o_\epsilon(B/\log B)$ primes in $[\epsilon B,B]$ can be supplied. The primes below $\epsilon B$ contribute at most $(\epsilon+o(1))\pi(B)$; letting $\epsilon$ tend to zero proves the assertion. In particular support closure, presence of a parent for the **largest** label, the exact dyadic budget, and arbitrarily near abundancy two coexist with an extensive violation of the missing-parent condition at other labels. The asymptotic claims do not apply to the finitely many illustrative modifications outside the primary cutoff band in the numerical replay.

[Finite verification](verify_top_band.py) enumerates all low prime-power incidences and checks both the exact column identities and the high-row product majorant at 90 cuts on the five known unitary perfect numbers. At $a=729,B=2141$ in the fully closed finite replay, 132 of the 143 upper-band primes have no incoming supplier. In all five sample meshes the largest label is an actual binary root. [Output](TOP_BAND_LOG.txt).
