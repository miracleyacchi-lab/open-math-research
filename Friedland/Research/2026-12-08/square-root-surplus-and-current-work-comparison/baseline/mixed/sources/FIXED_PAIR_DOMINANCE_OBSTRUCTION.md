# Why full Grassmann dominance does not directly transfer to square mixed arms

2026-12-08 JST. This is an obstruction to one proof strategy, not an obstruction
to the required tangent span or a claimed counterexample to Friedland.

## General dimension bound

Fix all actual long-factor pairs \((y_i,z_i)\) in an original group
decomposition. Let one first-factor group have dimension \(d\) and \(t\)
own full marks. Its conormal \(W\), after all first-only arms and its
own long arms, depends only on its \(t\) projective first factors.
Assume its generic dimension is \(\delta\), and that promotion of one
chosen mixed mark gives an injective actual long-arm evaluation

\[
 M_x:W\hookrightarrow
 (B/\langle y_*\rangle)^*\oplus(C/\langle z_*\rangle)^*=H,
 \qquad\dim H=L=b+c-2.
\]

The image-plane map is a rational map from an open subset of

\[
 (\mathbf P^{d-1})^{t+1}
 \quad\hbox{to}\quad\operatorname{Gr}(\delta,H).
\]

The additional projective factor is the actual first-factor component of
the mixed mark. No other first factors enter this group's conormal: the
outside arms are whole A-group arms and depend only on their fixed long
pairs. Scaling any own or mixed first vector leaves the relevant subspace
unchanged. Consequently

\[
 \dim\overline{\operatorname{im}}\le(t+1)(d-1).
\]

In particular, a necessary condition for this rational map to be dominant
onto the full Grassmannian is

\[
 \boxed{\delta(L-\delta)\le(t+1)(d-1).}
 \tag{1}
\]

This bound applies to each fixed generic common-pair tuple; allowing all
long pairs to vary would be a different map, with a larger parameter
space, and (1) is not asserted for that map.

## An infinite original square family where dominance is impossible

Take \(a=9\) and any even \(m\ge70\). Put
\(r=\lceil9m^2/(2m+7)\rceil\) and \(L=2m-2\). Exact polynomial
division gives

\[
 \frac{9m^2}{2m+7}
 =\frac{9m}{2}-\frac{63}{4}+
   \frac{441}{4(2m+7)}.
\]

The last summand lies in \((0,3/4]\), so

\[
 r=\frac{9m}{2}-15.
\]

Use the prior valid first-factor partition \(9=4+3+2\) and floor
allocations \(t_d=\lfloor dr/9\rfloor\). They are

\[
 t_4=2m-7,\qquad t_3=\frac{3m}{2}-5,\qquad t_2=m-4,
 \qquad r-(t_4+t_3+t_2)=1.
\]

The pinned exact local pair, triple and quadruple theorems give residual
dimensions

\[
 \delta_4=46,\qquad
 \delta_3=[35-m/2]_+=0,\qquad
 \delta_2=m+22.
\]

The sum is \(m+68\le2m-2=L\), so the single mixed mark has sufficient
dimension to kill the whole residual conormal. Each individual group
evaluation is injective by the pinned promotion argument. Nevertheless,
for the pair group the difference between target Grassmann dimension and
parameter dimension is

\[
 (m+22)(m-24)-(m-3)=m^2-3m-525>0
 \qquad(m\ge70),
\]

and for the quadruple group it is

\[
 46(2m-48)-(6m-18)=86m-2190>0.
\]

Neither nonzero image-plane map can be dominant for any of these widths
when the common long pairs are fixed. Therefore the free-column proof's
full-Grassmann dominance mechanism cannot simply be transplanted to
these square group images by varying first factors alone.

The desired condition is only that the two actual images intersect
trivially. A low-dimensional image family may still meet that open
transversality condition. Nothing here proves the intersection is
nonzero, and no conclusion about an actual tensor defect follows.
A successful continuation must exploit the relative position of the
actual images or vary the common long pairs jointly; it need not prove
dominance onto the product of entire Grassmannians.

## Dependencies and verification

The exact local formulas and valid promotion ranges are the pinned
`quadruple-satellite-merging/PROOF.md`, blob
`25a939eca6d6d8f61020276bed7ea2bb128b4ba1`, and
`uniform-satellite-overmark/MIXED_NEXT.md`, blob
`f5c4918d870163de000d5b57ccc5bfca8cc4dec8`, both read at main
`b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`.
The algebraic inequalities are proved above. An independent integer
control script checks 1000 even widths, including the equality endpoint
\(m=70\), and does not substitute finite testing for that proof.
