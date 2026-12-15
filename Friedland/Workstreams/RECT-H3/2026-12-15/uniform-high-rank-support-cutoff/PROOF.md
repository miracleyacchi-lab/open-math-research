# All generic Gale ranks: a uniform support cutoff

Consider strict rectangular H3 with \(4\le a\le b<c<(a-1)(b-1)\), \(S=a+b,\ L=S-2,\ r=\lceil abc/(L+c)\rceil\). Assume a generic defect and work at a general point of the irreducible projectivized conormal bundle over the open of maximal tangent rank. Let \(p\) be the generic Gale span rank in the third direction. Then, for every \(p\ge5\),
\[
                 a<3p+3,\qquad b<10p^2 .
\]
There is no restriction on \(c\) beyond the original format. Thus each fixed generic rank leaves only a finite, explicitly bounded set of possible formats; equivalently \(p>\max((a-3)/3,\sqrt{b/10})\) uniformly. This is not a proof that all remaining ranks are impossible.

## First dimension

We use the labelled-basis and own-pair estimates from the low-rank work: with \(k\) the matrix rank at marked third slices,
\[
 k(L-k)\ge r,\qquad p[k(S-k)+c-p]>2rk .
\]
Consequently \(p>2r^2/[S(r+c)]\), since \(1/k\le (L-k)/r\). For \(Z=ab-S\) and \(b\le c\le Z\),
\[
 \frac{r^2}{r+c}\ \ge\ \frac{(ab)^2c}{(L+c)(ab+L+c)}
 \ \ge\ \frac{a^2b}{3(a+3)}.
\]
Indeed the middle expression has derivative of sign \(L(ab+L)-c^2\), so its minimum occurs at an endpoint. At \(b\) use \(L+b\le3b\); at \(Z\) the real rank \(abZ/(L+Z)>Z\), giving a lower bound \(Z/2\ge (a-2)b/2\ge a^2 b/[3(a+3)]\). Since \(S\le2b\), we obtain \(p>a^2/[3(a+3)]>(a-3)/3\), hence \(a\le3p+2\).

## Two projected incidences

Write the nonzero conormal tensor on its actual second and third supports as
\[
 T(x,y,z)=(My)^t A(x) (Nz),\qquad
 M:\mathbb C^b\twoheadrightarrow\mathbb C^v,\quad
 N:\mathbb C^c\twoheadrightarrow\mathbb C^p ,
\]
where \(A(x)\) is a linear \(v\times p\) matrix pencil with no common left or right kernel. The marked pairs satisfy
\(A(x_i)^tMy_i=0,\ A(x_i)Nz_i=0\). The \(My_i\) and the \(Nz_i\) span the respective spaces, since \(r>c\), and all are nonzero by permutation symmetry on the irreducible bundle. Likewise \(t=\operatorname{rank} A(x_i)\) is independent of the label, with \(1\le t\le p-1\); \(v\le at\) by using the first \(a\) independent \(x_i\). Put
\[
 \Delta=at-v-p,\qquad D=at(v+p-t)-v^2-p^2 .
\]
Two necessary inequalities are
\[
 tr\le \min(vb,pc)+D,                                      \tag{1}
\]
and, if some \((t+1)\)-minor of the pencil is not identically zero,
\[
 r\le a+at(v+p-t)-v^2 .                                    \tag{2}
\]
For (1), project the incidence to generic \((x_i,y_i)\), forgetting \(N\). Charge the \(x_i\) freely, then count the pencil on the basis \(x_1,\ldots,x_a\) for \(at(v+p-t)\) parameters. The map \(M\) adds \(vb\) and the \(r\) independent \(y_i\) each cost \(t\) linear conditions. Changes of core coordinates by \(\mathrm{GL}_v\times\mathrm{GL}_p\) act freely in the fibers: surjectivity of \(M\) fixes the first change, then no common right kernel fixes the second. Subtract \(v^2+p^2\). Transposing and retaining \(N\) gives the other inequality. For (2), retain only the \(x_i\). After \(a\) free basis points and the same pencil count, each further \(x_i\) lies on a proper polynomial zero set. Left multiplication by \(\mathrm{GL}_v\) alone is free since the column spaces span the full support. The resulting dimension bound proves (2), with no bound on the degree of the polynomial needed.

## Bounded pencil forces a support gap

If every pencil matrix has rank at most \(t\), then
\[
                    \Delta\ge2(a-3).                          \tag{3}
\]
Use independent **auxiliary general** slices, not the labelled slices for this argument. Their rank is \(t\). The common intersection of their column spaces is zero: if a fixed vector lay in the column space for general \(x\), the augmented \((t+1)\)-minors would vanish identically, so the vector would lie in the column spaces at all rank-\(t\) marked points too. It would annihilate the spanning \(My_i\). Similarly the common row intersection is zero.

Any general \(a-1\) auxiliary slices span both supports. Indeed they span a hyperplane in the first factor avoiding all marked \(x_i\). If their columns missed a direction, some nonzero covector \(w\) would give \(w^t A(x)=\ell(x)\lambda^t\) for the equation \(\ell\) of this hyperplane and a nonzero \(\lambda\) (no common left kernel). At every marked point \(\ell(x_i)\ne0\), hence \(\lambda^tNz_i=0\), impossible. Transpose for the row assertion.

Let \(u,u'\) be the increments in column and row dimension for two general slices. They are positive by the vanishing common intersections. Moreover \(u+u'\le t\). In fact, for general slices \(B,C\), vanishing of the complementary block by differentiating the rank bound at \(B\) implies \(C\ker B\subset\operatorname{im} B\cap\operatorname{im} C\); the dimensions are \(u'\) and \(t-u\). Thus each pairwise intersection has positive dimension. For a fixed general slice the intersections with two other general slices are distinct, since otherwise a fixed positive-dimensional space would lie in every general slice. Consequently on adding the third and each subsequent general slice, overlap with the preceding sum gains at least one over the pairwise intersection. With \(a-1\) slices this gives
\[
 v\le t+(a-2)u-(a-3),\qquad p\le t+(a-2)u'-(a-3).
\]
Adding proves (3).

## Quadratic bound

If \(\Delta\ge4(a-3)/3\), use
\[
 \min(vb,pc)\le\frac{bc}{b+c}(v+p),\qquad
 tr\ge\frac{atbc}{b+c}-\frac{at(a-2)}4
\]
in (1), since \(bc/(b+c)^2\le1/4\). As \(bc/(b+c)\ge b/2\) and
\(D=(v+p)\Delta+2vp-at^2\le at(\Delta+2p-t)\), we have
\[
 b\le \tfrac{19}{8}at+\tfrac{3a}{8(a-3)}t+\tfrac{3a}{2(a-3)}p^2 ,
\]
using \(t(2p-t)\le p^2\). For \(a\ge8\), \(a/(a-3)\le8/5\) and \(at\le(3p+2)(p-1)\), so the right-hand side is less than \((57/8+12/5)p^2<10p^2\). For \(a\le7\) it is at most \((145/8)(p-1)+6p^2<10p^2\) since \(p\ge5\).

Otherwise (3) fails; (2) applies. Because \(v\le at\),
\[
 r\le a+at(p-t)+v(at-v)
 \le a+at[2p-t+4(a-3)/3].
\]
On the other hand \(r\ge ab^2/(a+2b-2)\ge ab/2-a(a-2)/4\). Hence
\[
 b\le a/2+1+2p^2+\tfrac83(p-1)(3p-1)<10p^2 ,
\]
where \(a\le3p+2\). This exhausts all pencils, at every generic Gale rank \(p\ge5\).
