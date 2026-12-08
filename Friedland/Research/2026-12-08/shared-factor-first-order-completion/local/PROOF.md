# Low-own-count half arms and the actual shared evaluation image

2026-12-08 JST. All vector spaces are over \(\mathbb C\). This is a
local interpolation theorem for the same actual labels. It does not
prove independence of the images belonging to different first-factor
blocks, and it does not settle the full Friedland conjecture.

The baseline and fully promoted ranks below use the retained
[exact pair theorem](../../../2026-12-07/exact-pair-rectangular/PROOF.md).
The previously proved
[high-own-count half-arm theorem](../../actual-two-block-completion/pencil/PROOF.md)
applies to \(b\le t<c\). The theorem here treats the complementary
strict range \(2\le t<b\). The boundary \(t=b\) must use that previous
formula; the low-count capacity \(c-1\) must not be extended across it.

## 1. Actual spaces and the exact theorem

Let \(P,B,C\) have dimensions \(2,b,c\), where

\[
2\le t<b\le c,\qquad E\ge1.
\tag{1}
\]

There are \(t\) own labels \((x_i,y_i,z_i)\) and \(E\) external
labels, one distinguished as \(0\). Every label contributes its first
arm \(P\otimes y_i\otimes z_i\). Each own label additionally contributes
both long arms. The distinguished external label has a nonzero first
component \(x_0\in P\), which is used when adding a long arm at that
same label. The other external first components are irrelevant here.

Write \(K\subset P^*\otimes B^*\otimes C^*\) for the annihilator of
this partial tangent space. Its distinguished first arm implies
\(F(-,y_0,z_0)=0\). Consequently the actual evaluations are

\[
M_B(F)=F(x_0,-,z_0)\in y_0^\perp,\qquad
M_C(F)=F(x_0,y_0,-)\in z_0^\perp.
\tag{2}
\]

Put

\[
D_0=2bc-t(b+c),\quad L=b+c-2,\quad f=[D_0-2E]_+.
\tag{3}
\]

**Theorem 1.** Generically in the product of these actual factors,

\[
\begin{aligned}
\dim K&=f,\\
\dim\ker(M_C|_K)&=[D_0-2E-(c-1)]_+,\\
\dim\ker(M_B|_K)&=[D_0-2E-(b-1)]_+,\\
\dim\ker((M_B,M_C)|_K)&=[D_0-2E-L]_+.
\end{aligned}
\tag{4}
\]

In particular, if \(g=[D_0-2E-(c-1)]_+\),

\[
\begin{aligned}
\operatorname{rank}M_C&=\min(c-1,f),\\
\operatorname{rank}M_B&=\min(b-1,f),\\
\operatorname{rank}(M_B|_{\ker M_C})&=\min(b-1,g),\\
\operatorname{rank}(M_B,M_C)&=\min(L,f).
\end{aligned}
\tag{5}
\]

The two single-arm statements concern the same labels and the same
baseline \(K\). They hold simultaneously on a nonempty open, as do
the fully promoted rank and all the ranks in (5).

## 2. The actual normal form

Since \(t<b\le c\), the \(t\) own \(y_i\) together with \(y_0\)
are independent on a nonempty open; the corresponding assertion holds
for their \(z\)'s. Choose coordinates simultaneously so that

\[
y_i=e_i,\quad z_i=f_i\quad(1\le i\le t),\qquad
y_0=e_*,\quad z_0=f_*.
\tag{6}
\]

Here \(*=t+1\) in each long space. The own first directions and
\(x_0\) can be taken pairwise distinct. Let \(w_i\subset P^*\)
annihilate \(x_i\), and let \(w_0\) annihilate \(x_0\). These are
pairwise distinct covector lines.

Represent a dual tensor by its \(b\times c\) array of \(P^*\)-valued
cells. The own tangents impose exactly the following constraints:

* The marked \(t\times t\) square is zero. Off the diagonal, the two
  distinct own long-arm evaluations force both components to vanish;
  on the diagonal the own first arm does so.
* Cell \((i,\alpha)\), \(i\le t<\alpha\), lies in \(w_i\).
* Cell \((\beta,j)\), \(j\le t<\beta\), lies in \(w_j\).
* Cells with both indices unmarked are unrestricted two-dimensional
  covectors.

Its dimension is \(D_0\). Add the distinguished \(C\)-arm
\(x_0\otimes y_0\otimes C\). In row \(*\), the marked cells vanish
because \(w_j(x_0)\ne0\), and each unmarked cell becomes a covector
in \(w_0\). Thus this half-arm imposes \(c\) independent conditions
on the own-only normal space. Add the shared first arm at \(0\):
it kills the remaining one-dimensional cell \((*,*)\).

Set \(m=b-t-1\ge0\), \(q=c-t\ge1\), and \(d=t+1\ge3\).
The resulting normal space has dimension

\[
N=D_0-c-1
 =2mq+(dq-1)+mt,
\tag{7}
\]

and consists of the following three disjoint arrays:

* A free core of \(m\) rows and \(q\) unmarked columns, with two
  components per cell.
* A row strip of \(d\) rows (the own rows and row \(*\)) and \(q\)
  unmarked columns, with row directions \(w_1,\ldots,w_t,w_0\),
  and the single cell \((*,*)\) removed.
* A column strip of \(m\) free rows and \(t\) marked columns, with
  the column direction \(w_j\) in column \(j\).

This is the actual conormal at the displayed tuple. In contrast to an
overmarked row-quotient witness, no missing own-span hypothesis is being
replaced by a formal normal space: the coordinate normalization (6)
itself belongs to the stated independence open.

## 3. Actual rank-one probes attain the half-arm bound

An ordinary external label \((y,z)\) imposes the \(P^*\)-valued
evaluation \(F(-,y,z)=0\), hence at most two scalar conditions. We
construct an ordered list of actual pairs \((y,z)\) that removes two
dimensions per label, except possibly for the final single dimension.

First kill every free core cell by its coordinate pair. Each kills its
two unrestricted components. To process the strips, the basic operation
is to pair two scalar cells in one column and different row directions:
\(y=e_i+e_j\) and \(z=f_\alpha\) kill both because \(w_i,w_j\)
are independent. Its transposed version pairs two cells in one row with
distinct column directions.

For the row strip:

* If \(d\) is even, pair all cells within each nondistinguished column.
  In column \(*\), there are \(d-1\) cells; pair all but one. Its
  remaining own row can be chosen arbitrarily.
* If \(d\) is odd, pair all \(d-1\) cells in column \(*\). In every
  other column leave one cell and pair the others. Choose the leftover
  rows alternately as two distinct own rows. For two such columns
  \(\alpha,\beta\) with leftovers in distinct rows \(i,j\), the
  probe \((e_i+e_j,f_\alpha+f_\beta)\) kills both leftovers: its
  other two cells have already been killed. This leaves at most one
  scalar cell.

For the column strip, if \(t\) is even, pair cells within every free
row. If \(t\) is odd, leave one cell per free row, choosing leftover
columns alternately among two distinct marked columns; pair consecutive
leftover rows by the transposed cross operation. Again at most one scalar
cell remains, whose marked column can be chosen arbitrarily when it is
needed. Empty strips cause no exception.

Postpone all possible final single-cell probes until both strips have
been processed. Both strips have an odd leftover only if \(t\) and
\(m\) are odd. Then \(t\ge3\) and \(d=t+1\) is even. Choose the
row-strip leftover \((i,*)\) and column-strip leftover \((\beta,j)\)
with distinct own indices \(i\ne j\). One actual probe

\[
y=e_i+e_\beta,\qquad z=f_*+f_j
\tag{8}
\]

kills both. Its other cells are the zero marked-square cell \((i,j)\)
and a previously killed free-core cell \((\beta,*)\). The surviving
directions \(w_i,w_j\) are independent. If only one leftover remains
overall, one coordinate probe kills it last.

Every prefix of this list therefore removes \(\min(2h,N)\)
dimensions after \(h\) ordinary external labels. Take its first
\(E-1\) probes; once the normal space is zero, extra probes may be
arbitrary. This gives half-arm conormal

\[
[N-2(E-1)]_+=[D_0-2E-(c-1)]_+.
\tag{9}
\]

For the reverse inequality, the own normal dimension on its generic
open is \(D_0\), the shared half-arm gives at most \(c\) conditions,
the shared radial arm at most one additional condition, and the other
\(E-1\) radial arms at most two each. Thus (9) is also a lower bound
on that open. The constructed actual tuple supplies a nonzero minor,
so (9) is the generic dimension. All relevant coordinate changes use
invertible minors; their denominators can be cleared in the original
factor coordinates.

This proves the \(C\)-half assertion. Interchanging the two long
spaces gives the \(B\)-half assertion; the strict hypothesis is
\(t<\min(b,c)\), which is symmetric. Fully promoting label \(0\)
leaves \(t+1\le b\) own points and \(E-1\) external points. The
retained exact pair theorem gives

\[
[2bc-(t+1)(b+c)-2(E-1)]_+
 =[D_0-2E-L]_+.
\tag{10}
\]

The baseline is its corresponding \((t,E)\) formula. Subtraction
gives (5). These four rank opens concern one irreducible space of
actual factors; a product of their nonzero minors is nonzero. This
justifies simultaneous genericity without independently prescribing
any quotient maps.

## 4. An exact formula retaining the image correlations

The ranks alone do not describe the relative position of two different
blocks' images. The following representation records explicitly where
the common-factor correlations enter.

Keep (6), and normalize the first coordinates on an affine chart as

\[
x_0=(1,0),\qquad x_i=(1,\lambda_i),\qquad
0\ne\lambda_i\ne\lambda_j.
\tag{11}
\]

The affine normalization means restricting to nonzero first coordinates
and absorbing their scaling into the actual rank-one factors. Put
\(\theta=(1,0)\), \(w_0=(0,1)\) in \(P^*\) and

\[
\ell_i=(1,-1/\lambda_i)\in\operatorname{ann}(x_i),
\qquad \ell_i(x_0)=1.
\tag{12}
\]

Let \(S\) be the conormal after the own tangents and the distinguished
radial arm, before the other \(E-1\) external arms. Set

\[
W=y_0^\perp\oplus z_0^\perp,
\qquad M=(M_B,M_C):S\longrightarrow W.
\tag{13}
\]

There is an explicit right inverse \(J:W\to S\). For
\((u,v)\in W\), place \(u_j\ell_j\) in cell \((j,*)\) for
own rows \(j\), and \(u_j\theta\) there for free rows. Place
\(v_k\ell_k\) in cell \((*,k)\) for own columns \(k\), and
\(v_k\theta\) there for other unmarked columns. Set all remaining
cells, including \((*,*)\), to zero. This obeys the own tangent and
shared radial constraints, and \(MJ=\operatorname{id}_W\).

Its kernel

\[
U=\ker M
\tag{14}
\]

is exactly the conormal of the \(t+1\) full points (own plus shared),
before any other external arms. It has dimension

\[
D_{\rm full}=2bc-(t+1)(b+c),
\qquad S=U\oplus J(W).
\tag{15}
\]

Let \(T:S\to(P^*)^{E-1}\) stack the actual evaluations at the other
external pairs, and write \(T_U=T|_U\). Then \(K=\ker T\). The
actual full image is exactly

\[
\boxed{\operatorname{im}(M|_K)
 =\ker\!\left(W\xrightarrow{TJ}(P^*)^{E-1}
                   \longrightarrow\operatorname{coker}T_U\right).}
\tag{16}
\]

Indeed \(u'+Jw\in K\), with \(u'\in U\), exists if and only if
\(TJw\in\operatorname{im}T_U\). For an external pair \((y_e,z_e)\)
the corresponding component of \(TJ\) is explicitly

\[
z_{e,*}\sum_{j\ne *}y_{e,j}\widehat\ell_j u_j
\; +\;
y_{e,*}\sum_{k\ne *}z_{e,k}\widehat\ell_k v_k,
\tag{17}
\]

where \(\widehat\ell_i=\ell_i\) at own indices and
\(\widehat\ell_i=\theta\) at free indices. The same own slopes
appear in both summands. The same actual \(y_e,z_e\) also define
\(T_U\). Formula (16) is therefore an actual Schur-complement
description, not a replacement by a freely chosen matrix of quotient
evaluations.

Generically the retained full-promotion theorem gives

\[
\operatorname{rank}T_U=\min(2(E-1),D_{\rm full}).
\tag{18}
\]

Equations (4) and (16) give the rank of the induced constraint on \(W\)
as \(L-\min(f,L)\). No extra genericity of that induced matrix is
asserted.

## 5. Consequences and the remaining global issue

If \(f\ge L\), the actual evaluation image is all of \(W\). If
\(0<f\le b-1\), both projections of its \(f\)-dimensional image
are injective. It is therefore the graph of an isomorphism between its
actual \(B\)- and \(C\)-projection images. In particular this applies
to one-, two-, or three-dimensional residuals whenever \(f\le b-1\).
The graph and its two projected spaces are constrained by (16)–(17).

In a global decomposition, the outside labels for one pair are also
own or mixed labels for other pairs. Local nonzero minors pull back to
the common product of factors when the prescribed local factor maps
are surjective, giving simultaneous local ranks. That argument alone
does not prove that the small graphs from different pairs are in direct
sum inside the common \(W\). Such a direct-sum minor is a separate
remaining obligation. This theorem supplies its exact individual ranks
and an actual-factor formula for its entries, without closing that
obligation.

The accompanying compact verifier assembles literal partial tangent
columns, then adds the same distinguished \(B\)- and \(C\)-arms.
It is a check of these formulas, not a substitute for the uniform proof.
