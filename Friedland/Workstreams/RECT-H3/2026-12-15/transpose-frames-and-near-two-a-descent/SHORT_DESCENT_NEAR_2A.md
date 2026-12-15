# Multiple leading old probes give exact short-third descent up to 2a−O(√a)

**M, independently audited including the 60,000 reciprocal widening.** Let \(a\ge64\) and
\(a\le b<c<a+b-2\), \(\delta=a-(c-b)-2\ge2\). Let the old
literal budget \(r_0\) satisfy \(J=4r_0-a(b+c-a+2)>0\), and let
\(\nu\) be its generic old conormal dimension. Write
\[
 t=\lceil\sqrt a\rceil+2,\qquad g=a-t .
\]
Then at the literal budget \(r_0+a\) and width \(b+2,c+2\), the
generic conormal dimension is at most
\[
       \max(0,\nu-\min(J,2g)).
\]
For critical \(\delta=1\) the old multi-shared proof already pays
the whole \(J\) (because \(J<a/2+4\le a-2\) for \(a\ge64\)).
This is a conditional-*budget* width descent, not by itself a full
proof of moderate-width H3. The last section combines it with
the reciprocal seeds for a rigorous broader wide-width consequence.

## 1. Low old A-flattening exclusion: a rational-curve specialization for this purpose only

For generic \(r_0\) old triples, every nonzero old conormal \(T\)
has first flattening rank at least \(k=\lfloor a/8\rfloor+1\).
To prove this we are allowed to specialize the old first vectors
to the distinct points \(x(t_i)=(1,t_i,\ldots,t_i^{a-1})\) of a
rational normal curve and make the other factors generic.
This specialization is used only to exclude low-flattening
conormals, **not** to claim full tangent rank on such a curve.

Fix a hypothetical nonzero \(T\) of first flattening rank \(p\le a/8\)
and let \(s_*\ge1\) be the normal rank of its polynomial matrix
\(M(t)=T(x(t),-,-)\). The polynomial is nonzero because those
first vectors span the first space. A nonzero \(s_*\times s_*\)
minor has degree at most \(s_*(a-1)\). At any \(t_i\) where
the matrix rank drops by \(d_i=s_*-\operatorname{rk} M(t_i)\),
that chosen minor vanishes to order at least \(d_i\): perform
constant row/column basis changes on the submatrix at that point
and expand the determinant, with at least \(d_i\) zero rows at
the center. Thus
\(\sum_i d_i\le s_*(a-1)\). For these fixed \(T\), the
old B/C arm equations \(M(t_i)z_i=0,\ y_i^tM(t_i)=0\)
cost exactly \(2\operatorname{rk}M(t_i)\) independent scalar
conditions on \((y_i,z_i)\); empty fibers in a chosen
nonzero-vector chart only strengthen the dimension estimate.
The total cost is at least \(2s_*(r_0-a+1)\).
We did not even need the first-axis radial constraints.

The projective stratum of such \(T\) has dimension at most
\[
 p(a-p)+p s_*(b+c-s_*)-1 .
\]
Indeed choose its p-dimensional A-covector support. Of a fixed
basis of a curve samples, one of finitely many size-p sublists
restricts to a basis on that support. Then \(T\) is determined
by its p matrix evaluations there, each of rank at most \(s_*\).
The integer budget obeys \(r_0\ge a(b+3)/4\), while \(c\le b+a-3\).
After dividing by \(s_*\), the incidence cost is at least
\(a(b-1)/2+2\). The stratum dimension divided by \(s_*\)
is at most
\[
 p(b+c-1+a-p)\le p(2b+2a-4-p)
             \le p(4b-4-p)\le a(b-1)/2.
\]
Here we used that \(p(a-p)/s_*-p s_*\) decreases for \(s_*\ge1\),
and \(b\ge a,p\le a/8\). Thus these low-flattening conormals
are excluded for generic old y,z on the curve specialization.
Absence is an open condition on *all* old factors (project the
closed projective incidence of tensors of bounded flattening
rank satisfying the literal tangent equations). Therefore it
holds in the generic old configuration as well.

Consequently, on **any** subspace \(\mathcal E\subset\mathcal C_{\rm old}\)
of dimension \(d\), a generic chosen first vector \(x\) gives
evaluation \(T\mapsto T(x,-,-)\) of rank at least \(\min(d,k)\).
Indeed for each nonzero projective \(T\) the possible x where it
vanishes form a linear locus of codimension at least k;
fiber dimension proves the assertion. We also use the already
audited fact that generic \((y,z)\) gives rank at least \(\min(d,2)\)
for \(T\mapsto T(-,y,z)\) on every such subspace: two independent
pointwise collinear bilinear vector polynomials would have a
common primitive vector in the polynomial UFD and would either be
proportional or yield a rank-one flattening. The latter is impossible
on any axis for these old conormals since \(r_0>b+c-2\) by the exact
arithmetic from the multi-shared note; the old marks are full spark.
The previous bound is independent of this low-rank specialization.

## 2. Independent grouped old evaluations

Only \(J>g\) and \(\nu>g\) need discussion; otherwise the audited
multi-shared theorem already gives the claimed decrease.
Use its exact chart with t pure and g shared owners. Let
\(E_g\subset\mathcal C_{\rm old}\) be the subspace imposing all g
shared scalar evaluations
\[
             T_0(e_s,y_s,z_s)=0\quad (s>t).
\]
It has dimension \(\nu-g\) generically, as proved there.
Let \(H\subset E_g\) be the image of the actual base conormal
under restriction to the old diagonal. It need not fill \(E_g\).

Let \(m=\min(g,\nu-g)\). Choose m distinct shared owners as probe
pairs, and distribute these among the t active first directions,
at most \(k_{\rm eff}=t-2=\lceil\sqrt a\rceil\) probes per direction.
This is possible since \(t(t-2)\ge g\). Also \(k_{\rm eff}\le k\)
for \(a\ge64\), since \(a/8\ge\sqrt a\) there. Choose for each
assigned pair s an extra radial evaluation at first direction
\(x_j\) of the active row to which it is assigned:
\(T_0(x_j,y_s,z_s)\).
For generic simultaneous old/marked data, these m evaluations have
rank m on \(E_g\).

Here is the exact sequential proof, allowing repeated active first
directions. At an active direction with q assigned pairs, the
remaining old space \(\mathcal E\) has dimension at least \(2q\),
because the total desired number of new constraints is \(g+m\le\nu\);
for this group alone we must still impose 2q. Choose the active
first vector x generically so that its matrix evaluation on
\(\mathcal E\) has rank at least q, by §1. At the next pair,
choose generic y,z for which \(T\mapsto T(x,y,z)\) is nonzero.
If \(K=\ker(T\mapsto T(x,-,-))\) on the current
\(\mathcal E\) is nonzero, require in addition a nonzero \(T\in K\)
to have \(T(-,y,z)\ne0\) (a nonempty open since the tensor is nonzero).
Now choose the shared first vector \(x_s\) with its scalar evaluation
nonzero on K. It is independent from the active scalar, which kills K,
and after imposing both, the rank of matrix evaluation at x drops
by exactly one (total dimension drops by two and K by one).
If \(K=0\), choose the shared first vector to make its scalar
independent from the active scalar; this is possible since
\(\dim\mathcal E\ge2\) and the generic old radial rank is at least
two. In this case the restricted matrix evaluation at x stays
injective and enough dimension remains for the remaining pairs.
Repeat, then choose each of the unassigned g−m shared scalar
evaluations generically one at a time. All nonempty conditions
are open. The first vectors of active rows and shared owners
can simultaneously be independent: choices made generically
can avoid their already selected span, or intersect the full-basis
open after producing nonempty rank opens. Change to their common
first basis so these directions are \(e_j,e_s\). This establishes
the required rank in the same coordinates as the literal chart.

## 3. Genuine leading probes and rank after projecting them out

In the multi-shared chart keep the same distinct new-coordinate
parameters \(u_i\) and the same active/inactive pure-new kernel relations.
Use \(t-2\) linearly independent scalar classes modulo \(\langle1,u\rangle\)
on the pure indices, for example \(u_i^2,\ldots,u_i^{t-1}\) by the
Vandermonde determinant. Give each probe pair assigned to a fixed
active first direction a different class. For each class \(p\),
let \(Y_p\) be the sum of its assigned shared old y-vectors and
\(Z_p\) the analogous sum of z-vectors. The leading tilts of the pure
marks are \(dY_i=\sum_p p_iY_p,\ dZ_i=\sum_p p_iZ_p\).
In the active row j, the output in class p is exactly
\[
 f_j(Y_p)+g_j(Z_p)
     =-\sum_{s\text{ in class }p} T_{0,j}(y_s,z_s)/(u_s-u_j),
\]
by the shared first-arm equations (j is active, so has no
inactive correction). The right side defines a linear readout \(P\)
on \(E_g\), including old tensors which have no actual base lift.
For every matched row/class, coalesce its assigned shared \(u_s\)
toward the active \(u_j\), and normalize that readout by \(u_s-u_j\).
Other shared parameters in the same class are assigned to distinct
active rows, so their normalized coefficients approach zero.
Multiple matched shared parameters in different classes may approach
the same active center with distinct small displacements, causing no
conflict because those lines are different classes. All parameters
are distinct at small nonzero displacements. §2 now gives
\(\operatorname{rank}(P|E_g)\ge m\) on a nonempty open, hence
generically together with the earlier conditions.

For \(T_0=0\) every shared \(F_0(y_s)+G_0(z_s)\) is zero, so
the leading tilts give the zero sequence, in both active and
inactive rows. Inactive equations contain only the stated
literal old correction terms, also zero when \(T_0=0\).
Thus the exact leading linear map \(L\) on base conormals
factors through \(H\). Its rank \(\ell\) is at least
\(\operatorname{rank}(P|H)\), and the image in old conormals of
its kernel has dimension \(\dim H-\ell\).
The leading data fix \(L\) before independent generic second tilts.
Use an actual one-parameter two-scale pencil: on \(\ker L\),
apply the exact first-derivative tests of free generic tilts
modulo \(\operatorname{im}L\); linear Schur elimination shows a
finite leading/second mixture achieves both ranks. After that
choice, the ordinary tangent perturbation parameter lifts the
first derivative rank from actual tangent-kernel relations.
No new virtual test row was used.

For \(T_0=0\) the old/shared/rank-stratum incidence of the
multi-shared proof is unchanged. Projecting through a space of
dimension \(\ell\) loses at most that many in the rank bound.
For pairs its projective residual dimension is at most
\(-J+g-1+\ell\). For a single sector it is at most
\(k'(c+2-k')-2r_0+g-1+\ell\), where \(k'\) is its map rank.
For \(\delta\ge2\) and \(\delta\le a-3\), the old parabola bound
used in that proof strengthens to
\[
 2r_0-\max_{k'\le a}k'(c+2-k')\ge a-2+J/2
                          \ge \min(J,2g).
\]
Indeed if \(c\ge2a-2\) the non-J part is \(a\delta/2\);
otherwise it is at least \(\delta(a-\delta)/2\ge a-2\).
The second inequality holds because \(2g\le2a-4\).
Consequently all zero-old strata, after this projection, have
projective dimension at most \(\ell-(\min(J,2g)-g)-1\).
Their vector residual has dimension at most
\(\max(0,\ell-(\min(J,2g)-g))\). Incidence uses freely varying
generic second tilt vectors after fixing old/shared data, and only
the uniform quotient-dimension loss; generic raw parameter strata
of the finite rank maps can be restricted to their nonempty opens.

Combining with the old image gives dimension at most
\[
 \dim H-\min(\ell,\min(J,2g)-g).
\]
Since \(\dim(E_g/H)+\operatorname{rank}(P|H)\ge
\operatorname{rank}(P|E_g)\ge m\), and
\(\ell\ge\operatorname{rank}(P|H)\), this is at most
\[
 \nu-g-\min(m,\min(J,2g)-g)
       =\max(0,\nu-\min(J,2g)).
\]
This proves the asserted unconditional actual descent. The argument
also works with fewer active modes if desired: q probes at one
fixed active direction only need the no-low-flattening bound k≥q.

## 4. Wide critical consequence, not full H3

For \(a\ge60{,}000\), combine with the independently audited
all-gap reciprocal seed proof and its a≥60,000 refinement
(the explicit estimates are repeated in RECIPROCAL_60K.md). The reciprocal proof
extends verbatim to \(J\le2g<2a\) with the following replacements:
large \(\delta\ge73\) gives
\(P\ge73a(a-1)>72a^2\ge4S_*^2+JS_*\).
For small \(\delta\le72\), \(D\ge2a-76>1.998a\),
\(P<144a^2\), and the same slope interval centered at \(9/\delta\)
still gives \(4.2a<X<4.3a\), \(S_{\max}>7.9a\),
and \(\sigma\le P/(9X)<3.81a<S_*\).
The remaining reciprocal crossing arithmetic did not use a smaller
J once the preceding \(b\le3a\) saturation case was ruled out.
Thus in each parity choose the exact reciprocal seed or an
already-full member of that plateau, then propagate at exact rate J
by the theorem (or the old multi-shared result if \(\delta=1\)).
Consequently for \(a\ge60{,}000\) all strict short-third formats
satisfying
\[
   b\ge \left\lceil
     \frac{a(a-2)^2}{2(2a-2\lceil\sqrt a\rceil-7)}
   \right\rceil
\]
are proved, all gaps and both parities. Indeed \(2g-3\) is the
denominator inside the factor two, and \(J<P/S+4\le2g+1\)
whenever \(S\ge P/(2g-3)\). The nonzero literal determinant
gives the official integer grid by interpolation. Earlier moderate
widths and the long-third side remain genuinely open in this note.


**All widths in seven short gaps below the boundary.** At \(a\ge60000\) and \(1\le\delta=L-c\le7\), all \(b\le3a\) are already archived. At \(b>3a\), \(D/S<1/4\); hence the actual critical \(J<P/S+4< 7a/4+4\le2a-2\lceil\sqrt a\rceil-4\). The exact-rate reciprocal argument therefore covers all these widths. If \(\delta=1\) use the prior multi-shared bound, as \(J<a/4+4\le a-3\).
