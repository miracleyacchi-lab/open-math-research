# All strict equality layers: mixed owner packing with no rounding loss

Assume strict H3 and the notation of G1–G7 (star-boundary-routing and parity-free-star-routing). Write \(L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R\). For every
\[
                    E=t(L-t+1),\qquad 2\le t\le a,
\]
the genuine tangent span is full. This establishes attachment B1. We use the proved G3 arithmetic \(a\ge2t+1,\ L\ge4t,\ R\ge L+1\) and \(L\ge 4t+(t-1)/2\) for \(t\ge3\), the G2 shared bridge, and the G7 fixed-rank state calculation. G3/G5/G6 leave only \(t\ge4,\ R<tc,\ \lceil(tc-R)/(t-1)\rceil L>tc\).

## 1. Fractional rectangle bound for every subset of ordered stars

Let \(\rho\) denote the fixed matrix rank, \(d\ge2\) the number of labels in one ordered donor group, \(e\) the number of selected directed crossings. As in G7 each selected centre uses both directed edges with every later label. Write
\[
 \delta_d(\rho)=\big\lfloor(2d-\rho)_+^2/4\big\rfloor,\qquad
 \lambda(d,\rho)=1-\delta_d(\rho)/(d(d-1)).
\]
The exact G7 cost **beyond the \(d\) radial diagonals** is at least \(\lambda(d,\rho)e\). For rank one this is trivial. For \(\rho\ge2\), the ratio is nonincreasing in \(d\): where \(x=2d-\rho\ge0\), \(\delta_{d+1}-\delta_d=x+1\) and \((d-1)(x+1)\ge x^2/2\ge2\delta_d\) because \(x\le2d-2\); the zero range is immediate. Use induction on \(d\), the one-label case having zero crossing cost.

If the first label is not selected, apply induction and monotonicity. Otherwise put \(m=d-1\) and \(e'=e-2m\). In the three possible G7 transitions (neither, one or both effective centre vectors nonzero), subtract the radial baselines. The resulting lower bounds from induction are respectively
\[
 2\rho-1+\lambda(m,\rho)e',\qquad
 \rho-1+m+\lambda(m,\rho-1)e',\qquad
 2m+\lambda(m,\rho-2)e'\quad(\rho\ge3).
\]
For the last transition at \(\rho=2\) the quotient rank is zero and the bound is \(m\) instead. A term with \(m=1,e'=0\) is interpreted as zero when multiplied by \(e'\). Each bound is affine on \(0\le e'\le m(m-1)\). At the upper endpoint each is the exact cost of that transition followed by a complete rectangle in the quotient, hence at least the full-rectangle minimum \(\lambda(d,\rho)d(d-1)\). At zero each is at least \(2m\lambda(d,\rho)\): use
\(m\lambda(d,\rho)\le\min(m,\rho-1)\)
since for \(\rho\le2d\) we have \(d(d-1)-\delta_d=d(\rho-1)-\lfloor\rho^2/4\rfloor\) and for \(\rho>2d\) the claim is immediate. Use also \(\lambda(d,2)=1/d\). Interpolation proves the bound. In particular the number of contributing donor groups is irrelevant.

## 2. Uniform scalar gate

A source of size \(s<t\) has quotient \(A=a-s,\ B=b-s\). Put
\[
 l=t-\lfloor s/2\rfloor,\quad j=t-s,\quad
 D_s=E-s(L-s+1)=j(A+B-1-j).
\]
Then \(A,B\ge2l,\ j\le l-1\), so \(D_s\le(l-1)(A+B-l)\). Allow this source arbitrary external ordered-star subsets on at most \(l\) labels per group (including any trailing \(l\)-label suffix). Earlier labels with no selected star contribute just their independent diagonals. By §1, for \(e\) ordinary directed tests in total, loss relative to \(e\) is at most \(e\,\delta_l(\rho)/(l(l-1))\).

For \(e\le D_s+1,\ \rho\ge2\), this loss is at most \((A-\rho)(B-\rho)\). Indeed put \(z=A+B-4l\ge0,\ x=2l-\rho\). When \(\delta_l>0\) the upper bound is
\[
 \frac{x^2}{4}\left(3+\frac z l+\frac1{l(l-1)}\right)
 \le x^2+xz\le(A-\rho)(B-\rho).
\]
For \(e=D_s-1\) omit the last summand in parentheses, so the spare margin at rank two is at least \(x^2/4=(l-1)^2\), enough for G2's one extra rank-two loss. Rank one is excluded even by the \(R-s-1\ge A+B-1\) ordinary radials after dropping the special bridge label. Thus G1 gives zero for \(D_s\) or \(D_s+1\) ordinary tests and exactly a line for \(D_s-1\); the latter is suitable for a clean G2 bridge.

## 3. Owner counts and bridges

Write
\[
 tc-R=n(t-1)+j,\quad 1\le j\le t-2,\qquad s=t-j,\quad v=c-n-1.
\]
Divisibility is already covered, and \(n<tc/L<n+1\) by the global budget and the remaining rounding obstruction. Use \(n\) singleton owners, one size-\(s\) owner and \(v\) size-\(t\) owners, exactly \(R\) marks. The latter have zero residual. Since \(c\ge L/2+2\), \(n\ge\lfloor t/2\rfloor\ge2\). A size-\(d\) owner offers stars of half-weights \(1,\ldots,d-1\), total \(T_d=d(d-1)/2\). The budget reads
\[
             nD_1+D_s\le 2vT_t+2T_s.
\]

The partial source needs \(D_s=j(L-t-s+1)\) directed tests, and \(D_1=(t-1)(L-t)\). If \(D_1\) is even, use no bridges; round \(D_s/2\) up if necessary, affordable since the supply is integral in half-weights. Give the partial owner's stars to singleton 2. If \(D_1\) is odd, \(t\) is even and \(L\) odd. Then \(ab,E,R\) are even, so \(n\equiv j\equiv D_s\bmod2\). Pair the singleton sources in order, adjoining the partial source last if \(n\) is odd. Each pair reserves one last weight-one star as a G2 bridge. Normally these come from \(B=\lceil n/2\rceil\) distinct size-\(t\) groups. Give each such group's other stars to the first singleton of the **next** pair cyclically. Give the partial group's own stars to singleton 2. This is outside its own partner if it is paired, and all preloads go to distinct singleton bins. Exception: if \(n=2\) and \(D_1\) odd then \(t=4,\ j=2,\ s=2\); use the partial owner's sole star for the singleton bridge and set \(B=0\). Also set \(B=0\) when \(D_1\) is even. No preloaded singleton receives more than \(T_t\le\lfloor D_1/2\rfloor\).

## 4. Partial and residual packing

Give the partial source \(m=\lfloor D_s/2\rfloor\) half-weights if bridged, otherwise \(\lceil D_s/2\rceil\). Use the trailing \(l\) labels (weights \(1,\ldots,l-1\)) in
\[
 q=\lceil m/T_l\rceil\le\left\lceil\frac{L-t-1}{t-1}\right\rceil
 \le\frac{L-2}{t-1}
\]
unreserved size-\(t\) groups. Indeed \(D_s=j(L-t-s+1)\), \(s\ge2\), and \(l(l-1)\ge j(t-1)\) by \(l=\lceil(t+j)/2\rceil\). The first ceiling is unchanged if \(m\) is replaced by the unrounded \(D_s/2\) when rounding up. Any remainder is a subset sum of \(1,\ldots,l-1\).

We verify \(v-B-q\ge n\), equivalently the integer \(F=c-2n-B-1\) is at least \(q\). It suffices to show \(F>(L-2)/(t-1)-1\), since this implies \(F>q-1\) and \(F,q\) are integers. For \(t\ge6\),
\[
 F>c(1-5t/(2L))-3/2\ \ge L/2-5t/4+1/2-5t/L.
\]
At \(L=4t\) this lower bound is \(3t/4-3/4>3+2/(t-1)\); its derivative is greater than \(1/(t-1)\). For \(t=4,5\) with \(B=0\) use \(F>L/2-t+1-4t/L\), which already suffices at \(4t\) and has larger derivative. Otherwise \(t=4,\ n\ge3,\ L\) odd, so \(L\ge19,\ c>3L/4\); hence \(F>3L/4-9>(L-2)/3-1\).

Fill singleton bins to \(\lfloor D_1/2\rfloor\), including preloads. Put any surplus in one waste bin of its exact remaining weight, nonnegative by the budget and bridge parity. Sort all still unassigned stars in descending weight. At weight \(w\) there remain at least \(n\) copies of each smaller weight, from the \(n\) completely untouched groups. Therefore the total vacant capacity is at least \(w+n(w-1)>(n+1)(w-1)\); some bin fits this star. This proves exact packing by induction to zero residual. No remaining star belongs to a singleton owner. All bridge groups were withheld from ordinary assignments to their two partners, and the partial group's own stars avoid its partner; thus the G2 cleanliness requirements hold.

Apply §2 and G2 simultaneously on the intersecting nonempty opens. Each assigned centre uses the perturbation toward its target singleton or partial source (or the sum for a bridge) at its own increasing power of \(\epsilon\) in the donor order. As in G5, normalized differences of the two genuine tangent-arm equations yield the selected directed crosses, even for a donor with positive scalar residual. At zero these and the pure conditions kill every component. A nonzero minor persists at some nonzero \(\epsilon\); usual interpolation gives the fixed grid. This solves all equality layers, not the non-equality layers or full H3.
