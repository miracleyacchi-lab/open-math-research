# Half-arm interpolation and actual two-block transversality

2026-12-08 JST. All spaces are over the complex numbers. This proves the
two-block obligation in Section 7 of
[the allocation theorem](../../shared-factor-completion/allocation/PROOF.md)
for its stated family. The construction uses the same actual point labels
and shared long factors. The family was already solved by other constructions;
the new conclusion is attainment of its sharp fixed-axis mixed-label budget.
It does not settle arbitrary critical tensor formats.

The exact pair conormal ranks used below are retained results from
[exact-pair-rectangular](../../../2026-12-07/exact-pair-rectangular/PROOF.md).
The interpolation argument below is elementary and does not replace its
actual factors by independent generic quotient maps.

## 1. A general half-promotion theorem, including both parities

Let \(P,B,C\) have dimensions \(2,b,c\), let \(b\le t<c\), and
put \(n=2b-t\), \(q=c-t\). Choose \(t\) own labels and \(E\ge1\)
external labels, one of which is distinguished as label \(0\). At every
label count the first arm \(P\otimes y_i\otimes z_i\). At the own
labels count both long arms. At label \(0\) add only the half-arm
\(x_0\otimes y_0\otimes C\), with nonzero \(x_0\in P\).

**Lemma 1.** The generic conormal dimension is exactly

\[
\boxed{
g(t,E)=
\begin{cases}
[(n-1)q-2E+1]_+,&n\ge3,\\
[q-E]_+,&n=2,\\
0,&n\le1.
\end{cases}}\tag{1}
\]

If \(n-1=2m\ge2\) and \(E=mq\), a witness can be chosen with
conormal a line supported on the distinguished quotient column \(z_0\).
Its contraction in the first direction \(x_0\) is nonzero. Each other
quotient column receives \(m\) ordinary external labels, while the
distinguished column receives \(m-1\) ordinary labels and label \(0\).

### Identification on the actual generic open

Take the own \(z_i\) linearly independent, the own first directions
pairwise distinct and different from \(x_0\), and the own \(y_i\)
spanning \(B\). A dual tensor is a map from \(C\) to
\(P^*\otimes B^*\). The own \(C\)-arms impose values in

\[
R=\operatorname{ann}\langle x_i\otimes y_i:1\le i\le t\rangle.
\]

Every own column vanishes. Indeed its own \(B\)-arm first makes
that value \(\eta_i\otimes u\), where \(\eta_i(x_i)=0\). The other
own \(C\)-arms give \(u(y_j)=0\) for \(j\ne i\); the own first arm
gives \(u(y_i)=0\). The own \(y_j\) span \(B\), so the value is zero.

Write \(Z\) for the span of the own \(z_i\). After the half-arm the
remaining unknown is in \(R_0\otimes(C/Z)^*\), where

\[
R_0=\operatorname{ann}
\langle x_i\otimes y_i\ (1\le i\le t),\ x_0\otimes y_0\rangle,
\qquad \dim R_0=[n-1]_+.
\tag{2}
\]

For \(n\ge3\), put \(d=n-1\), \(N=dq\). Label \(0\) gives at
most one further condition; every other external label gives at most
two. This proves the lower bound \([N-2E+1]_+\). For \(n=2\),
\(R_0\) is a line, so every radial label gives at most one condition
on its \(q\) coefficients, proving \([q-E]_+\). If \(n\le1\),
\(R_0=0\) generically.

### A polynomial witness for the required row/probe ranks

For \(d=n-1\ge1\), choose distinct covector lines
\(\eta_0,\ldots,\eta_{d-1}\subset P^*\) and specialize the formal
row space to

\[
R_0=\bigoplus_{j=0}^{d-1}\mathbb C(\eta_j\otimes e_j^*).
\tag{3}
\]

This comes from actual rank-one row constraints as follows. In row
\(0\), use only the distinguished \(x_0\otimes e_0\), with
\(\eta_0(x_0)=0\). In each of rows \(1,\ldots,d-1\), use one own
constraint whose first vector annihilates \(\eta_j\). In each of the
remaining \(b-d\) rows use two independent own first vectors. The
own-label count is exactly

\[
(d-1)+2(b-d)=2b-d-1=t.
\tag{4}
\]

Choose \(q\) quotient columns. Put \(z_0\) in the distinguished
column \(0\), and \(y_0=e_0\). The shared first arm kills exactly
the cell \((0,0)\) of (3). Each other cell is a scalar unknown.

Two cells in the same column and distinct rows are killed by one
ordinary probe: take \(y=e_i+e_j\) and \(z\) that column. The two
resulting coefficient vectors \(\eta_i,\eta_j\) are independent.
Proceed as follows.

- If \(d\) is even, pair all cells within each column, except for
  one cell left in column \(0\) after its shared cell was removed.
  A final coordinate probe kills that one cell.
- If \(d\ge3\) is odd, pair all remaining cells in column \(0\).
  In every other column leave one cell, choosing its row alternately
  as row \(1\) or row \(2\), and pair the other cells internally.
  Pair these leftover columns: for leftover cells \((i,\alpha)\),
  \((j,\beta)\), use
  \(y=e_i+e_j,\ z=e_\alpha+e_\beta\). The cross cells have already
  been killed and \(i\ne j\), so this probe kills the two leftovers.
  If one leftover remains, use a final coordinate probe.

Order all within-column probes before the cross-column probes and
put the possible final single-cell probe last. Every prefix of
\(E-1\) ordinary probes adds precisely
\(\min(2(E-1),N-1)\) independent conditions after the shared one;
once all cells vanish, extra probes are harmless. This proves the
first line of (1). For \(d=1\), choose successive coordinate
columns: each probe kills exactly one further coefficient, giving
the second line.

There is a necessary distinction in this witness. The own \(y_i\)
miss row \(0\), so their span is not yet \(B\). We do **not** identify
the full actual conormal with the quotient at this degenerate tuple.
Instead fix independent own \(z_i\), write the formal quotient's
linear constraint matrix in its full \(2bq\) coordinates, and use
(3)–(4) only to prove its indicated maximal minor nonzero. Its entries
are polynomials in the original own \(x_i,y_i\), shared \(x_0,y_0\),
and probe factors. Intersect this nonzero-minor open with the nonempty
open where the own \(y_i\) span \(B\), the own first directions are
distinct, and the row constraints have generic rank. The parameter
space is an irreducible product of the actual factors. Only on this
intersection do we use the preceding actual-normal identification.
This proves the claimed generic ranks without a fictitious normal-space
genericity assumption.

For the even \(d=2m\), \(E=mq\) assertion, omit the last single-cell
probe. There are \(m\) probes in every nonshared column and \(m-1\)
in the shared column. Keep these column choices fixed when intersecting
the nonzero opens; all other columns remain zero and the shared column
has a one-dimensional kernel. Its nonzero value \(M\in R_0\) has
\(M(x_0)\ne0\): otherwise \(M=\eta\otimes u\),
\(\eta(x_0)=0\), and all own constraints give \(u(y_i)=0\), forcing
\(M=0\). This proves the last assertion.

### Sequential long-arm ranks and the full evaluation image

Keep \(b\le t<c\), \(E\ge1\), \(n=2b-t\ge3\), and \(q=c-t\).
Let \(K\) be the partial conormal before the half-arm is added. The
retained exact pair theorem and Lemma 1 give

\[
f:=\dim K=[nq-2E]_+,\qquad
g:=\dim\ker(C\text{-evaluation})=[(n-1)q-2E+1]_+.
\tag{4a}
\]

Promoting the shared point completely gives conormal dimension
\([(n-1)(q-1)-2(E-1)]_+\). Subtracting these exact dimensions proves

\[
\begin{aligned}
\operatorname{rank}(C\text{-evaluation on }K)&=\min(q-1,f),\\
\operatorname{rank}(B\text{-evaluation on the }C\text{-kernel})
 &=\min(n-2,g),\\
\operatorname{rank}(\text{full shared evaluation on }K)
 &=\min(f,n+q-3).
\end{aligned}\tag{4b}
\]

These are ranks of the actual successive maps, with the same long factors.
The boundary \(n=2\) differs: \(f=2[q-E]_+\), the \(C\)-rank is
\([q-E]_+\), and the subsequent \(B\)-rank is zero. It must not be
replaced by the first line of (4b).

There is also an exact image description whenever \(f\ge n+q-3\).
On \(R\subset P^*\otimes B^*\) define contractions
\(\mathrm{ev}_{x_0}:R\to B^*\) and
\(\mathrm{ev}_{y_0}:R\to P^*\), and set

\[
P_{x_0y_0}=\mathrm{ev}_{x_0}(\ker\mathrm{ev}_{y_0}),\qquad
Q=\operatorname{ann}(Z+\langle z_0\rangle).
\tag{4c}
\]

Generically \(\mathrm{ev}_{y_0}\) has rank two: quotienting \(B\)
by \(\langle y_0\rangle\), the \(t\le2b-3\) own rank-one vectors
remain independent, so adjoining \(P\otimes y_0\) adds two dimensions.
Also \(\mathrm{ev}_{x_0}\) is injective. A tensor in its kernel has
the form \(\eta\otimes u\), with \(\eta(x_0)=0\); the own first
directions differ from \(x_0\), and the own \(y_i\) span \(B\),
so their constraints force \(u=0\). Consequently
\(\dim P_{x_0y_0}=n-2\) and \(\dim Q=q-1\).

The own-column zeros and the shared radial first arm give the containment
of the full evaluation image in \(P_{x_0y_0}\oplus Q\). Its dimension
in (4b) equals \(n+q-3\) under the stated hypothesis, hence

\[
\boxed{\operatorname{im}(\text{full shared evaluation on }K)
       =P_{x_0y_0}\oplus Q.}\tag{4d}
\]

This description is determined by the own factors and the shared point.
It is not a transversality assertion between different blocks; their
relative position still has to be proved.

## 2. The ordinary pair's evaluation image is explicit

Now let \(b\ge6\) be even and put

\[
c=2b+2,\qquad r=\frac{b(b+1)}2.
\tag{5}
\]

Take disjoint own sets \(S,T\) of sizes \(b,b+1\), respectively,
and a shared mixed label \(0\). The remaining \(r-2b-2\) labels
give first arms in both pairs. Let \(K_S,K_T\) be the two actual
partial conormals, using all the same \(r\) long-factor pairs.
The retained exact pair theorem gives generically

\[
\dim K_S=3b,\qquad\dim K_T=b+1.
\tag{6}
\]

At label \(0\), both evaluation maps have target

\[
W=y_0^\perp\oplus z_0^\perp,\qquad\dim W=b+c-2=3b.
\]

Normalize the own \(y_j\), \(j\in S\), to a basis of \(B\),
and write their first factors as \((1,\lambda_j)\), with distinct
\(\lambda_j\). Write the first component of label \(0\) in this
pair as \((1,\gamma)\), with \(\gamma\ne\lambda_j\), and put
\(\Lambda=\operatorname{diag}(\lambda_j)\). A conormal tensor has
slices \(H_0=-\Lambda H_1\); both vanish on \(Z_S\), the span of
the own \(z_j\). The first arms at label \(0\) imply
\(H_1z_0\in\operatorname{ann}(y_0,\Lambda y_0)\).

It follows that its evaluation image is contained in

\[
L_S=D\oplus\operatorname{ann}(Z_S+\langle z_0\rangle),
\quad D=(\gamma I-\Lambda)\operatorname{ann}(y_0,\Lambda y_0).
\tag{7}
\]

On the usual nonempty open, \(\dim D=b-2\), so \(\dim L_S=2b-1\).
Promoting label \(0\) gives conormal dimension \(b+1\), by the
same exact pair theorem. Thus the actual evaluation rank is \(2b-1\)
and

\[
\operatorname{im}(K_S\longrightarrow W)=L_S.
\tag{8}
\]

In particular, once the local maximum is attained, this image is
determined by the own factors and the shared label; one does not need
Grassmannian dominance with respect to the remaining radial labels.

## 3. Complementarity with the promoted neighboring pair

**Theorem 2.** At generic actual shared factors in (5), the evaluation
images of \(K_S\) and \(K_T\) at label \(0\) are complementary in
\(W\). Thus the two-block condition (25) of the allocation theorem
holds on a nonempty open of its actual parameter space.

Choose \(Z_S,Z_T,z_0\) together as a basis of \(C\), using
\(b+(b+1)+1=c\) vectors. Every tensor in \(K_T\) vanishes on
\(Z_T\), by the own-column argument of Section 1. Therefore its
\(C\)-evaluation at the shared point lies in
\(\operatorname{ann}(Z_T+\langle z_0\rangle)\), a \(b\)-space.
Its intersection with the \(C\)-summand of (7) is zero. Consequently
membership in \(L_S\) first requires this \(C\)-evaluation to vanish.
This is precisely addition of the half-arm from Lemma 1 to the pair
with own set \(T\).

For that lemma the parameters are

\[
t=b+1,\quad n=b-1,\quad n-1=b-2=2m,\quad q=b+1,\quad
E=r-b-1=mq.
\tag{9}
\]

Its witness has a one-dimensional half-arm conormal, supported at
\(z_0\), with nonzero \(B\)-evaluation \(u\in y_0^\perp\).
The column construction has \(m\) ordinary labels in each of the
first \(b\) columns. Designate one label in each such column as the
corresponding member of \(S\); the other labels remain ordinary
external probes. Thus it preserves the required \(Z_S,Z_T,z_0\)
basis and uses exactly the original \(r\) labels. Here \(m\ge2\).
Independence of the \(b\) designated \(y_j\), and nonzero coordinates
of \(y_0\) in this basis, are additional nonempty open conditions in
the same freely chosen probe factors. They coexist with the column
rank conditions by a finite product of nonzero minors.

The half-arm adds at most \(b\) constraints to \(K_T\), because its
\(C\)-evaluation lies in the above \(b\)-space. At this witness its
kernel is a line, so \(\dim K_T\le b+1\). The exact pair maximum
gives the reverse inequality for every specialization. Hence this
witness also has \(\dim K_T=b+1\), and its \(C\)-evaluation has rank
\(b\).

It remains to keep the one nonzero vector \(u\) out of \(D\).
Write \(y_0=(\eta_j)\) and \(u=(u_j)\) in the designated basis.
Inside \(y_0^\perp\), membership in \(D\) is the single condition

\[
\sum_{j=1}^b\frac{\eta_j u_j}{\gamma-\lambda_j}=0.
\tag{10}
\]

All \(\eta_j\) are nonzero and \(u\ne0\), so the left side is not
the zero rational function of the independently variable \(\lambda_j\).
Choose distinct slopes avoiding (10) and \(\gamma\). These slopes
belong to the own first factors in \(S\) and do not affect \(K_T\)
or its half-arm kernel. The map

\[
K_T\longrightarrow W/L_S
\]

is now injective, and both spaces have dimension \(b+1\).

This injectivity is a nonempty open condition in the original common
factor space: express it as a maximal minor of the constraints defining
\(K_T\) together with the quotient evaluations, and clear the invertible
basis and slope denominators. Intersect this open with the nonempty open
where the ordinary pair has (8). A product of their nonzero polynomials
gives an actual tuple satisfying both; it is unnecessary to assert that
the column-pile witness itself already attains the ordinary pair maximum.
At that tuple

\[
W=\operatorname{im}(K_S\to W)\oplus
\operatorname{im}(K_T\to W).
\tag{11}
\]

The same conclusion holds generically. This proves the theorem.

## 4. Cycle consequence and a structural limit on extrapolation

The two orientations of (11), and every cyclic occurrence in the
allocation theorem, pull back to nonzero minors on the same irreducible
space of original factors. Their finite product is nonzero. Thus its
conditional cycle lemma applies: one nonzero scalar rescaling of an
actual mixed first-factor component makes the cycle map injective.
For

\[
a=b=2s\ge6,\quad c=4s+2,\quad r=s(2s+1),
\]

the sharp necessary fixed-axis budget \(k=s\) is therefore sufficient.
This complements its previously proved necessity. The underlying tensor
generic-rank family was already solved, including by a longest-axis
pure-pair construction; no additional Friedland family is claimed.

There is an obstruction to using precisely this two-block completion
in short rectangles. Suppose two pair residuals have own counts
\(b\le t_1,t_2<c\), with independent own \(z\)'s, spanning own
\(y\)'s, and \(z_0\notin Z_1\cup Z_2\). Their \(C\)-evaluation
images at the shared label are contained
in

\[
\operatorname{ann}(Z_1+\langle z_0\rangle),\qquad
\operatorname{ann}(Z_2+\langle z_0\rangle).
\]

For their full images to span \(W\), projection onto \(z_0^\perp\)
must be surjective. Its dimension forces

\[
(c-t_1-1)+(c-t_2-1)\ge c-1,
\quad\text{hence}\quad
\boxed{t_1+t_2\le c-1.}\tag{12}
\]

In particular the \((b,b+1)\) local type requires \(c\ge2b+2\).
The proved family lies exactly on this boundary. This is a structural
dependence of the shared long-factor images, invisible in the ranks of
the individual evaluation maps. It is an obstruction to this local
construction on its generic open, not a generic tensor-rank defect.
General critical formats require other local types or another mechanism;
their common-factor residual injectivity is not proved here.
