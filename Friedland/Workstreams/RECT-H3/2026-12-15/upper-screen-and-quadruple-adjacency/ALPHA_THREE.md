# An actual third receiver test at E=2L-3

**M.** Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil\), \(E=ab-r\). Suppose \(a\ge6\), \(E=2L-3\), and \(L\equiv0\pmod3\). Then the critical actual tangent span is full, yielding the official integer-grid witness. No size, aspect or rounded slack condition is used. The construction is independent of the Fourier chart. It does not by itself treat \(L\equiv1,2\pmod3\).

## 1. Layout and the additional equation

Put \(T=2c-r\). If \(T\le0\), use two owner labels per third axis. Their common normal space \(D(2)=(K_i\cap K_j)\) is zero by §2 below; unused labels do no harm. If \(T>0\), use \(T\) singleton sender axes and \(c-T\) disjoint pairs as receiver axes. This uses exactly \(r\) owner labels. The critical inequality \(rL\ge cE\) gives \(LT\le3c\). Put \(q=(L-3)/3\). Then \(qT\le c-T\), so assign \(q\) different receivers to each sender, with assignments disjoint.

Write \(\mathfrak W\) for the common bilinear radial annihilator. For each sender owner \(\alpha\) with third factor \(e_\alpha\), its conormal coefficient \(F\in\mathfrak W\) satisfies \(F\in K_\alpha\), so kills the first line \(x_\alpha\) and second line \(y_\alpha\). At an assigned receiver with owners \(i,j\) choose the third factors \(e_k-e_\alpha,e_k\). Thus its unknown \(H\in\mathfrak W\) satisfies \(H-F\in K_i\), \(H\in K_j\). Comparing at the two crossing pairs immediately gives \(F(x_i,y_j)=F(x_j,y_i)=0\).

For the **local nonempty open witness for one sender** (not a simultaneous specialization of all senders), for each of its \(q\) assigned receivers take an additional radial label \(\ell\) outside that sender and its assigned receiver labels. These \(q\) additional labels are distinct; there are enough because \(r\ge1+3q=L-2\). Specialize
\[
                          x_\ell=x_i+x_j,
\]
leaving \(y_\ell\) freely varying. Since \(H(x_\ell,y_\ell)=0\), the two row prescriptions give
\[
                          F(x_i,y_\ell)=0.
\]
Combining this with the inherited radial equation \(F(x_\ell,y_\ell)=0\) gives \(F(x_j,y_\ell)=0\) too. Thus all six entries of the actual two-by-three receiver rectangle with rows \(x_i,x_j\) and columns \(y_i,y_j,y_\ell\) vanish for \(F\). The original three radial equalities at \(i,j,\ell\) were included; this gives exactly three new independent *potential* tests, whose joint effect is proved below. No independent artificial receiver rows are added.

## 2. Exact dimension bounds

After quotient by the sender's two marked lines, the unknown \(F\) is a form of format \(A\times B\), \(A=a-1,B=b-1\). Dropping the one sender radial leaves \(r-1\) radial labels, now in \(q\) disjoint groups of three and independent outside these groups. At projected rank \(u\ge1\), for fixed \(F\ne0\), a two-by-three rectangle has codimension
\[
 C_{2,3}(u)=\min_{0\le j\le\min(2,u)}\{(2-j)(u-j)+3j\}
           =\begin{cases}2&u=1,\\4&u=2,\\5&u=3,\\6&u\ge4.\end{cases}
\]
Indeed \(j\) stratifies the rank of the two row images, costing the matrix rank codimension; the three column vectors then each satisfy \(j\) independent equations. The five free factors in the specialized receiver group are independent before the rectangle equations, and the removed \(x_\ell\) is prescribed by \(x_i,x_j\); all outside radial factors remain generic. Thus the incidence dimension relative to the free factor space is at most
\[
 u(A+B-u)-1-\{r-1+q(C_{2,3}(u)-3)\}.
\]
For rank \(\ge4\) the bracket is \(r-1+3q=r+L-4=(a-1)(b-1)\). For ranks \(1,2,3\), it is respectively at least \(L-1,2(L-2),3(L-3)\): explicitly the three sufficient inequalities simplify to \(ab\ge(10L-12)/3,\ ab\ge11L/3-5,\ ab\ge13L/3-9\). All hold at \((a,b)=(6,6)\) and strictly increase in margin as either dimension increases. Every nonzero projective rank stratum is therefore excluded for generic factors of the specialized sender packet.

To ensure persistence for **the full system of that packet**, include both \(F\) and the \(q\) receiver coefficients \(H_k\) as unknowns in the original linear conormal equations. Once \(F=0\), each \(H_k\in K_i\cap K_j\) vanishes for generic factors even under the specialization: after quotient by that receiver's two marked rows and columns, its extra radial \(\ell\) is identically zero but the other \(r-3=(a-2)(b-2)\) radial tests are generic enough to span the dual matrix space. To justify this last assertion despite the *other* specialized groups, fix the quotient by this receiver. In each other group the projected radials are
\[
 x_s\otimes y_s,\quad x_t\otimes y_t,\quad (x_s+x_t)\otimes y_{\ell'}.
\]
They admit a specialization to any three distinct coordinate cells having **a common row**, by taking \(x_s=x_t\) to that row and \(y_s,y_t,y_{\ell'}\) to the three distinct column directions. Allocate disjoint triples of such cells to the \(q-1\) other groups; there are \((a-2)\lfloor(b-2)/3\rfloor\ge q-1\) available triples, since for \(b\ge a\ge6\), \(3(a-2)\lfloor(b-2)/3\rfloor\ge(a-2)(b-4)\ge a+b-8=3(q-1)\). All remaining radials specialize freely to the remaining cells. So the quotient determinant is nonzero. These open conditions for the several receiver pairs and for \(F=0\) coexist on the irreducible specialized factor parameter space. In particular the full packet system is injective at that specialization, and its minor persists to an actual generic factor configuration without prescribing the extra radial labels. For an unassigned receiver, \(K_i\cap K_j=0\) generically even without extra-label specialization, by ordinary independent radial tests after quotient.

## 3. Actual simultaneous result

There is one nonempty open packet-rank condition for each sender, in the same full actual space of the \(r\) first/second pairs; their finite intersection is nonempty by irreducibility. A label chosen as an extra radial for one local witness can be an owner in any other packet; all constraints here are on the full actual radial list and no simultaneous extra-label specialization is needed. Combine those opens with the unassigned receiver opens. Every sender coefficient and every receiver coefficient then vanishes in the literal global conormal system for the specified \(r\) third factors. The actual tangent rank is full. A nonzero \(abc\)-row minor has total degree at most \(2abc\), so repeated univariate interpolation places all factors on the official integer grid.
