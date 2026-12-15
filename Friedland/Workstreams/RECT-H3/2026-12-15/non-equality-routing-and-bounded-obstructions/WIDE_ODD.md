# O2. Odd positive residual: complete wide allocation

Assume [O1's hypotheses](OVERLAP_BRIDGES.md), with \(\delta=E-f(t)\) odd, and \(R<tc\). Put \(T_d=d(d-1)/2,\ T=T_t,\ m=(\delta-1)/2,\ H=T-m,\ \eta=tL-E=2H-1,\ w=tc-R>0\). Thus \(0\le\eta c-wL<L+c\). Use
\[
 N=\lceil w/(t-1)\rceil,\quad v=c-N,\quad s=t-w+(N-1)(t-1)
\]
and \(N-1\) singletons, one owner of size \(1\le s<t\), and \(v\) large owners of size \(t\). These are exactly \(R\) labels. Call the first \(N\) owners small. Since \(N<tc/L+1,\ L\ge6t-2,\ c\ge L/2+2\), we have \(v\ge3N\) and \(v\ge10\): indeed
\[
 c-4N>c(1-4t/L)-4\ge(3t+1)(2t-2)/(6t-2)-4>-1.
\]
Any odd source of demand \(D_i\) may pair with another via a shared odd weight \(d\le D_i\), taking \((D_i-d)/2\) ordinary half-weights, by O1. An unpaired odd source takes \((D_i+1)/2\); at most one need be unpaired. Thus the total supply covers all planned demands, by the budget and integrality. Include an extra waste bin absorbing any surplus.

All ordinary bundles below are assigned to large targets first, avoiding their own owners. Afterwards, for any given bridge weight, assign still available stars to the prescribed pairs by Hall. Each slot excludes at most its two owners; each donor is excluded by at most one slot, since the pairs are disjoint. Hence it suffices that at least three stars of that weight are available and that the number of slots does not exceed this supply. This includes one extra ordinary slot for an unmatched large source when specified. No ordinary-graph cleanliness constraint is needed by O1. All stars left from large owners after this step can feed any small owner or be wasted. For \(N\ge2\), send the size-\(s\) owner's own stars to the first singleton; this fits even if that singleton takes a bridge of weight \(\delta\), since \((D_1-\delta)/2=(t-1)(L-t)/2\ge T_s\).

Greedy rule: after preloads, pack all remaining large-donor stars into the \(N\) small targets and waste bin by descending weight. At weight \(z\), it suffices that all strictly smaller items total at least \(N(z-1)\): the current item adds \(z\), making the total vacancies greater than \((N+1)(z-1)\).

## Case I: \(\delta\le t-1\)

Here \(N\ne1\): if \(w\le t-1\), then \(\eta<1+(w+1)L/c<2t+1\), contradicting \(\eta\ge(t-1)^2\). Pair the large owners among themselves using weight \(\delta\), so they need no ordinary stars. If one large remains, pair it with an odd small owner by weight \(\delta\) if possible; otherwise give that one large an ordinary weight \((\delta+1)/2\). Pair all remaining odd small owners using unit bridges, leaving at most one unmatched. For \(\delta=1\) at most \(\lceil c/2\rceil\) units are needed, leaving at least \(N\). For \(\delta\ge3\), at most \(\lceil v/2\rceil\) stars of weight \(\delta\), \(\lfloor N/2\rfloor\) units and one of the intermediate weight are used. Every weight retains at least \(N\) copies, sufficient for the greedy rule.

## Cases II and III: \(\delta>t-1\)

When \(N=1\), \(j=w=t-s\) gives \(2H-1<2j+3\), hence \(H\le j+1\le T-T_s\), so \(m\ge T_s\). Use one exceptional ordinary large-target bundle consisting of all small-owner stars and a subset of weight \(m-T_s\) from one large donor; such a subset exists by the consecutive weights. Set aside this donor, charging none of its remaining items in lower bounds. All remaining large-donor stars after allocation can be sent to the sole small target. When \(N\ge2\) there is no exceptional bundle. Write \(v'=v-\mathbf 1_{N=1}\) for the number of normal large donors, indexed \(0,\dots,v'-1\). The exceptional donor if present has index \(v-1\). Assign the \(v\) bundles indexed by these positions to large targets by cyclic shift two modulo \(v\).

Except for the explicitly designated weight-three pairs in Case III, pair odd sources by units, with at most one unmatched. Each large target takes ordinary weight \(m\) and one unit bridge or unmatched ordinary unit. If \(P\) special pairs have already been formed, at most \(\lceil c/2\rceil-P\) unit slots are needed.

## Case II: \(H\ne2\)

Each normal donor keeps a set \(U\) of weights of total \(H\) containing 1 and sends its complement as its ordinary bundle. As \(\delta>t-1\), \(H\ne T-1\). Let \(p\) be minimal with \(T_{p+1}\ge H\), and \(g=T_{p+1}-H\). If \(g=0\), take \(1,\ldots,p\); if \(g\ge2\), omit \(g\). If \(g=1\), \(3\le p\le t-2\), omit 2 and replace \(p\) by \(p+1\). Unit slots fit because \(v'\ge\lceil c/2\rceil\) and \(v'\ge9\).

For \(N\ge2\) at least \(\lfloor(v-N)/2\rfloor\ge N\) units remain. If 2 is present, the greedy test is immediate: for any \(z\ge3\) in \(U\), the smaller weights other than 1 sum to at least \(z-2\) per donor. If 2 is absent and \(H>1\), we claim \(v\ge5N\), leaving at least \(2N\) units; for \(U=\{1,4\}\) we claim \(v\ge7N\), leaving at least \(3N\) units. This suffices at the first weight after 1. At subsequent weights, the smaller retained weights other than 1 sum to at least \(z-3\) per donor, by the construction (including replacement of \(p\)).

For the first claim when \(p\le t-2\), use \(\eta\le(t-1)(t-2)\); hence
\(c-6N>c(1-6(t-2)/L)-6\ge 10(3t+1)/(6t-2)-6>-1\).
Otherwise \(g=2,\ \delta=5,\ t=4,5\). If \(c<6N\), then \(w\ge(t-1)(N-1)+1\). For \(t=4\) this gives \(22(3N-2)\le7(6N-1)\), impossible for \(N\ge2\). For \(t=5\), \(28(4N-3)\le15(6N-1)\) and \(c\ge16\) force \(N=3,\ c=17,\ L=28\); then \(a=b=15,\ R=100>tc\), impossible. For the second claim \(H=5,\ \eta=9,\ t\ge5\); when \(t\ge6\), \(c-8N>c(1-72/((t-1)L))-8>0\). For \(t=5,\ c<8N\) forces \(N\ge3\) and \(28(4N-3)\le9(8N-1)\), impossible.

## Case III: \(H=2\)

Here \(m=T-2\) and \(\eta=3\), so
\[
 c-5N>c(1-15/((t-1)L))-5>5,\qquad v\ge4N+6
\]
using \(L\ge22,\ c\ge13,\ t\ge4\).

If \(t\ge5\), pair the normal donors consecutively. From the first reserve 1 and 2, from the second reserve 1. Exchange the first donor's 3 with the second's 4, giving both ordinary bundles weight \(m\). An unmatched normal donor reserves 2 only. The shift two avoids self-donation. At least \(v'-1\ge\lceil c/2\rceil\) units are available. For \(N\ge2\) at least \(N\) remain after bridge allocation, and other remaining items are twos. This suffices for greedy.

If \(t=4\), then \(\delta=9,\ m=4\). Set \(P=\lfloor v'/4\rfloor,\ J=\lfloor v'/2\rfloor,\ b_0=v'-2P-J\in\{0,1,2\}\). Form these normal bundles:
- The first \(2P\) bundles take weight 3 from the corresponding donor. Pair their large targets using \(P\) shared stars of weight 3 (ordinary weight 3 plus the shared 3 gives \(2\cdot3+3=9\)).
- Bundle \(2P+i\), \(0\le i<J\), takes both twos from donors \(2i,2i+1\).
- The last \(b_0\) bundles take 1 and 3 from their corresponding donors.

These items are all distinct. The cyclic shift two also avoids self-donation for the middle bundles: \(2P+i+2-(2i+1)=2P-i+1>0\) since \(J\le2P+1\); the difference to \(2i\) is at most \(2P+2<v\). There are \(J\ge4\) unused threes for the \(P\) special bridges. At least \(v'-2\ge3\) unused units are available for the at most \(\lceil c/2\rceil-P\) other slots; the displayed lower bound on \(v\) shows this fits. For \(N\ge2\) there remain at least \(v-2-\lceil c/2\rceil+\lfloor v/4\rfloor\ge2N\) units. All other items have weight at most three, proving the greedy condition.

This exhausts odd residuals. The O1 nonempty open conditions hold simultaneously over the irreducible factor data. Each selected centre is perturbed at a successively higher power toward its target, or the sum of its two targets for a shared star. At zero the normalized genuine cross rows kill all scalar residuals; a nonzero minor persists, giving H3 by the usual fixed-grid interpolation. Combined with the wide even theorem and the known uniform slice case for \(R\ge tc,\ E\le tL\), this proves all \(t\ge4,\ a\ge3t,\ f(t)<E<f(t+1),\ E\le tL\), without further parity, divisibility or slack conditions.
