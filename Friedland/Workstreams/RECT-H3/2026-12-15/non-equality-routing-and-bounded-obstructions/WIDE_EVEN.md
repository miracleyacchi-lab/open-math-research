# Non-equality layers with even residual and a wide first axis

Assume strict H3, \(t\ge4,\ a\ge3t,\ f(t)=t(L-t+1),\ f(t)<E<f(t+1),\ E\le tL\), and \(\delta=E-f(t)\) **even**. Then H3 holds. Write \(R=r\). If \(R\ge tc\), use the existing [sliced-matching-transfer theorem case 2](../sliced-matching-transfer/PROOF.md) with \(K=t\) using the explicit assumption \(E\le tL\). Otherwise \(E<tL\). Write \(T_d=d(d-1)/2,\ H=T_t-\delta/2\ge1,\ w=tc-R>0\). Then
\[
 0\le 2Hc-wL=\sigma<L+c.
\]

Every owner of size \(s\le t\) has positive scalar residual \(D_s=E-f(s)\) and accepts arbitrary external ordered stars of group sizes at most \(t\), with no group-count constraint, as soon as their total directed count is at least \(D_s\). Indeed \(A=a-s,\ B=b-s\ge2t\), and \(D_s\le(t+1-s)(A+B-1-(t+1-s))\le t(A+B-1-t)\). By the fractional rectangle lemma, using \(e\ge D_s\) tests costs at least \(\lambda(t,\rho)D_s\) beyond diagonals. Put \(x=2t-\rho,\ z=A+B-4t\ge0\). For rank \(\rho\ge2\) with \(\delta_t(\rho)>0\), loss relative to \(D_s\) is bounded by
\[
 \frac{x^2}{4}\frac{3t-1+z}{t-1}\le x^2+xz\le(A-\rho)(B-\rho)
\]
because \(t\ge4,\ x\le2t-2\). Rank one is excluded by ordinary radials since \(R\ge L+1\), e.g. \(R\ge ab/3\) and \(a,b\ge12\). Thus every target needs only \(\lceil D_s/2\rceil\) half-weights. This extension uses no shared bridges.

Set \(s_0=2\) when \(t\) is even and \(L\) odd, and \(s_0=1\) otherwise. Put
\[
 N=\lceil w/(t-s_0)\rceil,\quad v=c-N,\quad
 s=t-w+(N-1)(t-s_0).
\]
Use \(N-1\) small owners of size \(s_0\), one of size \(s\in[s_0,t-1]\), and \(v\) owners of size \(t\). Exactly \(R\) labels are used. Every demand except possibly \(D_s\) is even, so the total rounded-up half-weight demand fits the integer supply by the budget. Also \(v\ge2N+2\): since \(2H\le(t-2)(t+1)\), \(N<(t+1)c/L+1\), and
\[
 c-3N>c(1-3(t+1)/L)-3\ge (3t+1)(1-3(t+1)/(6t-2))-3>1
\]
using \(L\ge6t-2,\ c\ge L/2+2\) and the right side increasing for \(t\ge4\).

If \(N=1\), write \(j=w=t-s\). Then \(2H<1+(j+1)L/c<2j+3\), so \(H\le j+1\le T_t-T_s\). Give all size-\(s\) stars to one size-\(t\) target. Pair size-\(t\) donors to size-\(t\) targets by a nontrivial cyclic shift. Supply \(\delta/2\) from each paired donor except that the designated target takes \(\delta/2-T_s\) from its donor. These are feasible subset sums of \(1,\ldots,t-1\). Send all remaining stars to the size-\(s\) owner.

For \(N\ge2\), give all small owners' stars to the next small owner cyclically. Each small bin's residual integer demand is at least two: at base size use \(D_{s_0}/2-T_{t-1}\ge (t-2)(L-2t)/2\); at the last bin use \(D_s/2-T_{s_0}\ge(L-2t+2)/2-1\). We next supply each of the \(v\) large targets exactly \(\delta/2=T_t-H\). All leftover items from large donors are unrestricted for small targets. Include a waste bin of the exact surplus. We describe both the supply and packing.

1. Suppose \(H\ne2,T_t-1\). Reserve an identical subset \(P\subseteq\{1,\ldots,t-1\}\) of total \(H\) from each large donor; send its complement to the next large target cyclically. Let \(p\) be minimal with \(T_{p+1}\ge H\) and \(g=T_{p+1}-H\). For \(g=0\) take \(1,\ldots,p\); for \(g\ge2\) omit \(g\). For \(g=1\) we have \(3\le p\le t-2\); omit 2 and replace \(p\) by \(p+1\). For each \(z\in P\) the sum of smaller items is at least \((z-1)/2\) except for \(P=\{1,4\},z=4\), as follows by summing the initial interval minus the indicated missing item(s). In this exceptional profile \(H=5,\ t\ge5\), and \(v\ge3N\) because \(c-4N>c(1-40/((t-2)L))-4>0\). Hence in every case the remaining smaller items at any step of descending greedy have total at least \(N(z-1)\). The current item also contributes \(z\), giving vacancies above \((N+1)(z-1)\), so a bin fits.

2. Suppose \(H=2\). Pair consecutive large donors, possibly leaving one over. For \(t\ge5\) reserve 1 and 2 from the first, 1 from the second; exchange the first donor's 3 with the second donor's 4, so both bundles now total \(T_t-2\). For \(t=4\) reserve 1 and 3 from the first; use the two bundles \(\{2,2\}\) and \(\{1,3\}\). A leftover donor reserves just 2. Assign the bundles indexed by the donor positions to large targets by cyclic shift two, avoiding all self-donations even for mixed bundles. For \(t\ge5\) at least \(v-1\ge N\) units remain and other items are twos. For \(t=4\) at least \(\lfloor v/2\rfloor\ge2N\) units remain since \(c-5N>c(1-10/L)-5>2\); other items have weight at most three. Apply the same descending test.

3. Suppose \(H=T_t-1\). Send the unit of each large donor cyclically to the next large target. Remaining items are \(v\) of each weight \(2,\ldots,t-1\). If waste equals one, move it to a small target (oversupply is harmless). Pack all items \(z\ge4\) in descending order, requiring room \(z+2\) so every nonzero residual bin remains at least two. This is possible since \(z+v\sum_{i=2}^{z-1} i>(N+1)(z+1)\) for \(z\ge4\). For a residual bin of size \(d\) its possible number of threes with the rest twos ranges in steps of two from \(d\bmod2\) to at least \((d-4)/3\). The sum of minima is at most \(N+1\le v\); the sum of maxima is at least \((5v-4(N+1))/3\ge v\) since \(v\ge2N+2\). The required parity holds by the total \(5v\). Thus exactly \(v\) threes and \(v\) twos fill the remaining demands.

As with B1, increasing perturbation powers at each donor make the assigned stars genuine directed cross tests. All the scalar gates coexist; full span follows. This result covers all allowed \(R\) in the stated wide, even non-equality range, not negative-capacity layers.
