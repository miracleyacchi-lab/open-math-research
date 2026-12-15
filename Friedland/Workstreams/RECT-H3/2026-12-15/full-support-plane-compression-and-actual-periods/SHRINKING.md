# A shrinking coefficient margin and a genuinely new higher-layer region

**M.** In strict H3 suppose
$$
 a\ge10^{30},\qquad 2\le Q=E/L\le a/300000,\qquad
 b\ge a^2/(120Q),\qquad
 \zeta=1-Qb/a^2\ge200\sqrt{Q/a}.
$$
Then the original tangent sum at critical rank is surjective, and the required integer-grid witness exists. Both $p<c$ and $p=c$ are allowed. Unlike a fixed coefficient gap, $\zeta$ may tend to zero. In particular this proves an unbounded negative region not covered by the prior coefficient-one asymptotic bounds.

Use the notation and all-support argument of the linear-$Q$ proof. Put $\theta=Q/a$ and $\Gamma=\sqrt\theta$. The rounding quantity $\xi=(E+1)/(ab)$ satisfies $\xi\le\theta(1+121\theta)$, using $L/b\le1+120\theta$. Thus
$$
 C_*-1<\frac{\xi}{1-2\xi}\le\theta(1+124\theta),\qquad
 C_*<1.00001.
$$
The preceding linear-$Q$ argument gives $H<(1+C_*D)m$ for $p<c$ and $H<C_*Qm$ for all supports. If $p=c$ then $c\le E$ and $Q^2>a/2$ as before. Apply fractional pure-arm interpolation with $v=E/B$, $e=\lfloor a/v\rfloor$, $t=\lfloor ev\rfloor$. Since $t\ge a-v-1$ and $v+1\le1.501Q$, we have $1/t<(1+2\theta)/a$. Multiplying this rounding factor by $H/(Qm)$ as in the preceding notes gives
$$
 \frac{nL}{am}\ge \zeta-126\theta-\frac{\mathbf1_{p=c}}{Q}-\frac1a
                     \ge198\Gamma .
$$
For the first estimate, the elementary product bound on the correction is $a[(1+1/t)H/(Qm)-1]\le Q+126Q\theta+\mathbf1_{p=c}$: substitute the movement bounds, $C_*-1\le\theta(1+124\theta)$, and $D=Q-1$. For the second estimate, $126\theta<.231\Gamma$ and, at $p=c$, $1/Q\le\Gamma$ by $Q^2>a/2$. Also $1/a<.1\Gamma$. This retains a first-velocity bound even though the coefficient gap shrinks.

Assume $m\ge.36\sqrt N$. Since $b\le a^2/Q$ and $L/b\le1.0004$, the last estimate yields $n>71Q$. Use exactly the same small-frame sets $U$ and $s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)$ as in the linear-$Q$ proof. Their old rank-incidence assertion is valid: it used only $b\ge2500a$ and $d/(AB)<.000004$. Thus $h_0>.95s_0n$ by its rank bound (*), as $2d/(nB)+2A/(s_0 B)<.05$. The aggregate leading-term proof gives
$$
 \frac{.45}{z+1}s_0 n r \le w H
$$
whenever $\binom{\lceil n/2\rceil+z}{z}\ge N$. The same all-support shadow subtraction of $s(r+H)$ is used here.

If $Q\ge a^{1/10}$ take $z=40$: then $(35 a^{1/10})^{40}/40!>a^3\ge N$. Also $s_0>2w/(\Gamma L)$. Indeed the $s$ entry satisfies $s>D w/C_*$ for deficient support or $s\ge c-L$ for full support; the $\lfloor A/3\rfloor$ entry exceeds $2/\Gamma$; and $\lfloor B/(2A)\rfloor\ge1/(240\Gamma^2)-2>2/\Gamma$ by $\Gamma\le1/\sqrt{300000}$. Since $ar/L^2>.99Q$, the last shadow inequality contradicts
$$
 H<1.00001 Qm,\qquad (.45/41)\,2(198)(.99)>4.
$$
If $Q<a^{1/10}$ take $z=\lceil a^{1/10}\rceil$. Then $\lceil n/2\rceil\ge70$, so $\binom{\lceil n/2\rceil+z}{z}\ge z^{70}/70!>a^3$ for $a\ge10^{30}$. Now $s_0>2(z+1)w/(\Gamma L)$. For the $s$ entry use its preceding lower bound and $\Gamma L>2(z+1)C_*$: explicitly $\Gamma L\ge2500\sqrt{2a}>2(z+1)C_*$. The $\lfloor A/3\rfloor$ entry exceeds $2(z+1)/\Gamma$ since $\Gamma\ge\sqrt{2/a}$. The $\lfloor B/(2A)\rfloor$ entry exceeds it by $480(z+1)\Gamma+480\Gamma^2<1$, using $\Gamma<a^{-.45}$. The factor $z+1$ cancels and gives the same shadow contradiction. Thus $m<.36\sqrt N$.

Finish by the actual plane compression of the linear-$Q$ proof, with $Z=(\sum J_i)^\perp$ also at full support. Its argument for $s_Z>.985DL$, selected lift independence, the exact radial correction, and outside span $e_*\le .8\sqrt N$ uses only $b\ge2500a$ and $Q\le a/300000$, so is unchanged. The sequential upper bound in units of $a^2b$ is now $.822\sqrt{Q/a}+.16<.162$ instead of $.822\sqrt{.8Q/a}+.16$, still below the lower bound $.47$. This proves full actual tangent rank. A full ordinary minor of degree at most $2abc$ gives the exact H3 integer grid by coordinate interpolation.

## Infinite family outside both earlier asymptotic gates

Take an integer $s\to\infty$ and put
$$
 a=4s^4,\quad b=16s^6-2000s^5,\quad c=4s^2L .
$$
For sufficiently large $s$ this is strictly admissible. Using $E=\lfloor ab/(4s^2+1)\rfloor$, direct expansion gives $Q=s^2-1/2+O(1/s)$, $\Gamma\sim1/(2s)$, $\zeta\sim125/s$, so the shrinking-margin theorem applies. The canonical layer is $t=s^2-1$ since $Q-t\to1/2$ and $t^2/L\to0$; in fact $tL<E<f(t+1)$, genuinely negative. The ratio $Qb/a^2$ tends to one, so no prior strip with a fixed gap (including the .8 strip) covers the tail.

Let $X=b/a$. The earlier asymptotic coefficient-one theorem on main 1f5529d9e29afe7ff9658a72f0fc66cf533154b6 requires a positive $\epsilon\le\zeta$ and $X\ge10^6\lceil1000/\epsilon\rceil^2$. This would require $X\zeta^2\ge10^{12}$, whereas $X\zeta^2\longrightarrow62500$. Its earlier all-$c$ theorem requires $a\ge (1+10\epsilon)X^2$, but $a/X^2\longrightarrow1/4$. Thus this family is outside both of those regimes; no assertion is made about every separate construction in the historical archive. The proof is not a finite family check.
