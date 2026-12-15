# All-rank exclusion at coefficient 9/2 for large aspect and E≥2L

In strict rectangular H3 suppose
\[
 a\ge1000,\qquad X=b/a\ge100,\qquad 2ac\ge9b^2,\qquad E\ge2L.
\]
Then the ordinary tangent sum is surjective and gives the original integer-grid conclusion. No upper bound on \(X\), no further growth requirement on \(a\), and no branch or matrix-rank condition is imposed. In particular a hypothetical full Gale support \(p=c\) is ruled out under the first three gates alone, since \(E>p\) under defect and \(c>2L\). The theorem does not settle \(E<2L\) in general or the entire strict range.

## Inputs and uniform bounds

Use the notations \(A=a-1,\ B=b-1,\ N=ab,\ Q=E/L,\ Y=Q-1,\ H=\dim\sum J_i,\ m=\dim J_i,\ n_1=\dim \pi_1J_i,\ n_2=\dim\pi_2J_i\), with other symbols as in the pinned inputs at 116b9c3815171b47dbf113d1e56a8a088a9d7eb4, under Friedland/Workstreams/RECT-H3/2026-12-15:
- all-c-coverage-and-mixed-hessian/MIXED_HESSIAN.md, test (M) and inequality calculation (5).
- linear-50-and-global-negative-packets/LINEAR_50.md, relaxed gates for (M): \(x\le n_1,\ y\le n_2,\ x+y\le m\).
- contact-planes-and-global-negative-peeling/CONTACT_PLANES.md, (1) and (3).
- bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md, (5) in both orientations.

Suppose a generic defect. Here \(m\ge1\) and \(p=c\) implies \(s>1\), since \(s=p-w\ge c-L\) and \(c>2L\); thus \(D=H\) in test (M). We have \(Q\le 2a/(9X)\), so \(a\ge9X\), \(L/c\le .225/X\), \(L\ge Xa\), and \(r>.9977N\).
Using \(H\le rm/(c-L)\) and \(r=cQ+\sigma/L,\ \sigma<L+c\), we obtain
\[
             H\le(1+.227/X)Qm\le1.00227Qm.
\]
Indeed \(\sigma/(cE)<1.003/(2L)\le .000502/X\), whereas
\((1+.227/X)(1-.225/X)>1+.00148/X\).
The fractional-arm correction factor \((1+.227/X)/(1-2/a)\) is at most \(1+.452/X\): use \(a\ge9X,\ X\ge100\) in the product \((1+.452/X)(1-2/(9X))\). As \(X A/L\ge.999 X/(1+X)\) and \(A/L\le1/(1+X)\), the two orientation estimates give
\[
               n_1>.53m/X,\qquad n_2>.99m.
\]
As in MIXED_HESSIAN.md (5), the movement/vertical bounds give
\[
 d-H+m+j\ \ge\ (1-2L/c)Y(L-m)\ \ge\ .9955Y(L-m).
\]
Here \(Y\ge1\).

The auxiliary submersion tests for (M) and CONTACT_PLANES (3) hold for \(t\le a\) and \(1\le e\le .98a\), in ambient product sizes \(a,b\) and \(A,B\). The count \(R\) of old labels is either \(r-t\) or \(r-1\). In either case \(R>.9976N,\ R-e+1>.9975N\), because \(a/N=1/b\le10^{-5}\). The minimum matrix rank \(K\) for forms through these generic old labels exceeds \(.995a\); indeed a rank bound \(k'\le.995a\) has dimension \(k'(a+b-k')\le(1-.005(1-.995/100))N<.996N\). The smaller product sizes can only decrease the dimension. Hence \(2K(R-e+1)>1.985aN>eN+(e-1)R\); the right side here also bounds that for the smaller product size.

## Large contact planes: mixed rectangles

Suppose \(m\ge.47a\). Choose
\[
        x=\lceil.495m/X\rceil,\quad y=\lceil2.03QX\rceil,\quad
        e=\lfloor\min(m,.98a)\rfloor .
\]
The integer \(n_1>.53m/X\) implies \(x\le n_1\) (no additive rounding penalty needed). We have \(y\le(4.06/9)a+1\le.453a<.99m\), and \(x+y\le.972m\) by \(x\le.00495m+1,\ m\ge.47a,\ a\ge1000\). Moreover \(x+y<.954a\) by \(m\le L\le(1+X)a\). Finally
\[
          xy-H+m+j\ge (.495\cdot2.03-1.00227)Qm+m\ge e.
\]
All gates in (M) hold. Since \(L-m>0\) (otherwise \(w=j=0\) and every member of \(P\) kills every first mark), (M) would imply \(.9955\,eY\le x+y\). But if \(e=m\), then \(.9955m>.972m\); otherwise \(.9955e\ge .9955(.98a-1)>.954a\). Contradiction.

## Small contact planes: thinner selections

Suppose \(m<.47a\). Then \(H<.00472E\) since \(L\ge Xa\). Set \(M=1\) for \(m=1\), otherwise \(M=\max(2,\lceil m/32\rceil)\), and \(t=\lceil(H+.96a)/M\rceil\), \(e=tM-H\). Choose a general \(M\)-plane in each \(J_i\) as in CONTACT_PLANES (3). For \(m=1\), \(t<.964a\) using \(H\le1.00227Q\). Otherwise \(M\ge2,\ H/M\le32(1.00227)Q<.072a\), so \(t<.554a\). In both cases \(t+M\le a\) since \(M\le.0157a\); and \(.96a\le e<.96a+M<.98a\). The plane test rearranges to
\[
 e(E-H-L+M)\le H(L-M).
\]
The left side exceeds \(.96(.5-.00472)aE\), the right side is less than \(1.00227(.47)aE\), a contradiction. Thus tangent surjectivity holds. As in the inputs, a nonzero full tangent minor has degree at most \(2abc\), giving a fixed witness on \(\{0,\ldots,2abc\}\) by repeated interpolation.
