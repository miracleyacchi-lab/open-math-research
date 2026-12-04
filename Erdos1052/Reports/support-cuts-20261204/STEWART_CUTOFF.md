# Sparse support and high exponents at the largest prime

Write $P=\max\operatorname{supp}(N)$, $T=\max_{p\mid N}v_p(N)$ and $f(x)=\log x/\log\log x$ for large $x$. For *any* fully support-closed prime-power configuration and all sufficiently large $T$,
$$ P>2T\exp(f(2T)/104). $$
Consequently, for each fixed $0<c<1/104$ and sufficiently large $P$,
$$ T\le(P/2)\exp[-c f(P)]. $$
The threshold is absolute over the choice of bases and effective for a given $c$; its numerical value has not been computed. The inverse follows by splitting off $2T\le P\exp[-c f(P)]$; in the complementary range $\log(2T)=(1+o(1))\log P$ and $f(2T)=(1+o(1))f(P)$, a contradiction. Bounded $T$ is absorbed as $P$ grows.

Apply Stewart’s Theorem 1.1 to $\Phi_{2T}(p,1)\mid p^T+1$ at the maximizer $p$. The dependence in that theorem is on $\omega(p)=1$ and the discriminant of $\mathbb Q(p)=\mathbb Q$, so it works even when the base moves. The guaranteed prime exceeds $2T$ and has order $2T$. This is an application of a published theorem; [Stewart, Acta Math. 211, Theorems 1.1–1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf). For the stronger assertion on almost *all* the logarithmic mass, see [ORDER_MASS.md](ORDER_MASS.md).

In an actual solution, or with merely exact dyadic budget and full support closure, $\omega(N)\le a+2\le T+2$. Hence for any fixed $A>0$ there are only finitely many such configurations with
$$ P\le C\,\omega(N)(\log(2+\omega(N)))^A $$
for any fixed $C>0$. The same holds with anchor number $m$ in place of $\omega(N)$, or whenever $T\ge\eta P$ with $\eta>0$ fixed. In each case $P$ is bounded by the previous inequalities (the exponential in $f$ dominates every fixed power of $\log P$), then $T$ is bounded either by the original Stewart inequality or its fixed small-$T$ range. The configuration count is then finite. In particular the one-eligible-target window $t>(P-1)/4$ from the previous session is asymptotically empty even when the repeated prime varies. Another consequence is that the largest gap between successive labels of the support, including 2 as its first label, is at least $(P-2)/(\omega(N)-1)\gg_c\exp(c f(P))$ in every unbounded sequence of exact solutions. This does not give an upper bound on $P$, or on the anchors when $P$ grows this fast.

For the exact known controls the support/exponent/anchor data and the unconditional elementary order tests are in [the replay](verify_support_cuts.py). The numerical tests do not evaluate Stewart's unknown effective threshold.
