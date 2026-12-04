# Primitive order requirements after contracting every regular run

In an exact unitary perfect integer write $t_p=v_p(N)$. An odd base is an anchor if $t_p>1$ or $(p+1)/2$ is not an odd prime. Every odd prime is in a unique regular run
$$z,\quad 1+2(z-1),\quad\ldots,\quad 1+2^{L_z}(z-1)$$
based at an anchor $z$. Indeed each regular row supplies its half-shift and its only possible regular successor is $2p-1$. Also $L_z<\operatorname{ord}_z(2)$ since at that index the putative larger label would be a composite multiple of $z$. [Earlier contraction](../joint-budgets-20261204/ANCHOR_RIGIDITY.md).

Consider distinct packets $(p,b)$ from binary or repeated odd rows $p^t$, with $b\mid t$, $t/b$ odd, for which an odd prime of order exactly $2b$ exists. This includes every $b\ge2$ except $(p,b)=(2,3)$ by Bang–Zsigmondy, and includes $b=1$ if $p+1$ has an odd prime factor. Choose one such witness for each packet. For every subfamily $E$,
$$
 |E|\le\sum_{z\ \mathrm{anchor}:\;\exists(p,b)\in E,\, 2b\mid 2^{L_z}(z-1)}t_z.
$$
One may replace $L_z$ by $\operatorname{ord}_z(2)-1$ for a weaker test requiring only the anchor bases and exponents. Every odd divisor of $b$ divides $z-1$ along the entire regular run. No vertex of that run supplies any odd divisor prime of $b$ in its own successor row.

Indeed each witness $q$ in the run has $q-1$ dividing the top label minus one. Each supplier selects a given witness at most once, since its order is unique. At a run of length zero the capacity is $t_z$. At positive length every internal singleton already receives its sole copy from its regular successor. The initial $z$ has room for at most $t_z-1$ more copies; its regular successor uses one. The top singleton receives at most one more. None of the selected binary/repeated sources is a regular singleton. This proves the cut including repeated target primes.

**FiveSupport.** The lone repeated odd base 5 has $L_5=0$ because $2\cdot5-1=9$. Only the binary source can send a witness to 5, at the unique order of 2 there. Thus each anchor, including 5, can accept at most one witness: *all these packets admit different anchors*. For every odd $d>1$, writing $t_{\rm o}$ for the odd part of $t$,
$$\#\{z\text{ anchor}:z\equiv1\pmod {2d}\}\ge
 \sum_{t\text{ in the list }(a,e),\ d\mid t_{\rm o}}\tau(t_{\rm o}/d)-\eta,$$
where $\eta=1$ only when $d=3$, $a$ is odd and $3\mid a$, and is zero otherwise. The count lists $b=2^{v_2(t)}s$, with $s\mid t_{\rm o}$ and $d\mid s$. No restriction on the number of branches is imposed.

If $5\mid d$, let $s$ count these packets. The chosen ordinary roots have disjoint subtrees. If $u$ of those subtrees have only one anchor, their bottoms are distinct Mersenne primes $2^{h_i}-1$: each bottom is a terminal, and its congruence to 1 modulo 5 precludes a five-charge there. Also $2^{h_i-1}\equiv1\pmod d$. The $h_i>1$ are distinct. Consequently
$$ u+\operatorname{ord}_d(2)\,u(u+1)/2\le a,\qquad m\ge1+2s-u. $$
These inequalities use the total ordinary dyadic budget and count the anchor 5 outside the selected trees. This extra bound only matters for exponents admitting such $d$; the general anchor congruence holds for any odd $d>1$. The [finite replay](verify_support_cuts.py) tests the capacity on all packet subsets in all five known solutions. No uniform anchor bound is claimed.
