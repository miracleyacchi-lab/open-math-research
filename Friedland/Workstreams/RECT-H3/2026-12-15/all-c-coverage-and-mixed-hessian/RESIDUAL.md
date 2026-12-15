# What remains outside the current negative routing criteria

This note describes a limitation of the proved constructions, not a counterexample to H3 or a claim about every archive theorem. In the strict negative interval let
\[
sL<E<(s+1)(L-s),\quad W=s(s-1),\quad Y=E-sL,\quad J=L-Y,\quad L=qJ+R.
\]
The current negative-routing routes from NEGATIVE_BEYOND, the variable-deficit/Euclidean and multicast packages, and the earlier cyclic and deep-cluster constructions give no conclusion if all their gates fail. With $s\ge100$, this happens on the following entire family of actual **perfect** formats, so the remaining arithmetic cases do not come solely from rounding surplus or a finite cutoff.

Fix an integer $s\ge100$, choose a prime $Q>2s$ and an integer $p$ with $3Q/5<p<2Q/3$, and put $a=Qs+p$. For each sufficiently large integer $n$ define
\[
 L=Qn,\quad b=L+2-a,\quad c=Q(b-n),\quad r=a(b-n).
\]
Then $b\ge a$, $b<c<(a-1)(b-1)$ for all large $n$: indeed $c/b\to Q-1$ and $1<Q-1<a-1$. Also $L+c=Qb$, so the critical rank is exactly $abc/(L+c)=r$. Thus $E=an=sL+pn$, $Y=pn$, $J=(Q-p)n$ and $\sigma=0$. In particular $\delta=J-s(s+1)>0$ eventually.

1. **Adjacent/peeled and variable deficits.** Here $q=2$ and $G=J-R=(2Q-3p)n>0$, tending to infinity, so the gates $G\le qW$ and $G\le(q+1)W$ both fail. For every allowed $2\le d\le s/50$ the Euclidean gap
\[
 G_d^*=J-(dL\bmod J)=n\bigl(Q-p-(dQ\bmod(Q-p))\bigr)\ge n ,
\]
where the upper test $(\lfloor dL/J\rfloor+1)(t-d)(t-d-1)$ is constant in $n$. The one-turn, Euclidean and residue-free cubic criteria all fail eventually. Also $J/W\to\infty$, excluding the particular perfect $J=2W$ construction.
2. **Whole-donor or cyclic carry.** The exact budget gives $v/u=Y/J\in(1,2)$, so no assignment of two private whole donors to every low target. Also $\gcd(L,J)=n<J-W$ eventually, excluding the cyclic carry gate.
3. **Multicast and free exceptional counts.** We have $Y^2+2WY$ quadratic in $n$, whereas $(\lfloor s/2\rfloor-1)LW$ is linear. For every allowed $1\le m\le\lfloor s/2\rfloor$, coprimality of $Q,p$ and $p>s/2$ give
\[
 A_m=mL\bmod Y=n(mQ\bmod p)\ge n.
\]
Hence $A_m>(\lfloor mL/Y\rfloor-1)W$ eventually, uniformly across the allowed $m$; this remains true with $(\lfloor mL/Y\rfloor)W$ in place of the displayed right side. The single-exception deep-cluster theorem also requires $\lfloor L/Y\rfloor\ge2$, whereas here that floor is one.

For instance $s=100,Q=211,p=130$, and every integer $n\ge2\cdot10^5$ satisfy all strict conditions and fail every routing test above (including the strengthened zero-demand version). These are paper-level elementary inequalities valid for the whole indicated family. They demonstrate that the remaining ratio obstruction is not closed by removing parity, denominator divisibility, or simply shaving one packet from the local starting threshold. An unrestricted proof needs a transfer geometry that mixes clusters or accepts arbitrarily high numerator/denominator in these fixed-$s$ limits, or a genuinely different high-rank argument.

## Interpretation as one-sided approximation

The free-$m$ condition compares $y=Y/L$ with $m/\lfloor m/y\rfloor$ on its upper side. Likewise the Euclidean gap condition compares $y$ with $1-d/\lceil d/(1-y)\rceil$ on its upper side (since $Q-p>d$ in the family, exact divisibility is absent). Both budgets tolerate an additive error of order $W/L$ with bounded numerator/denominator in the family. Thus combining the current two tests does not provide opposite-sided approximation. At a fixed nonmatching rational $y$ and with $L$ unbounded, neither test will work. This is an obstruction to this combination of tests, not to every possible specialization.

For the numerical family at \(n=200000\), the attached exact replay checks all displayed base inequalities without rounding. For larger \(n\), the strict dimensional bounds are affine differences with positive slopes; each quotient and normalized remainder in the gates is constant, so their failed linear inequalities persist. After division by \(n\), the difference for the multicast gate increases strictly. This reduces the numerical lower cutoff to endpoint checks, not a finite search for possible defects.
