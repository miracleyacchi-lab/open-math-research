# Retained deformation results and the exact scope of differential Horace

2026-12-08 JST. Independent review for the continuation from published
commit 3cb0f72. This note distinguishes reusable retained results,
the exact face-deformation calculation, and the determinant that
still needs a construction. It does not prove Friedland's conjecture
or assert an exhaustive literature or priority audit.

## 1. What is already retained

The following source paths are relative to Friedland/Research.
Their mathematical statements were read for this review; old files were
not modified.

| Source | Result that can be reused | Obligation that it leaves |
| --- | --- | --- |
| 2026-12-08/linear-surplus-and-attainable-kernel-jets/mixed/ATTAINABLE_KERNEL_JETS.md, Sections 2–5 | An actual common-factor arc gives saturated kernel modules. Its attainable leading kernel lies in \(\ker C_0\cap\ker(\pi C_1)\), with equality if this has the known generic dimension. One common Laurent receiver normalization can expose later observations. | The coefficient maps must come from the same factor arc. An arbitrary subspace of a jumped special kernel need not be attainable. |
| 2026-12-08/full-relation-jet-valuation/PROOF.md | Constant pivot/kernel changes and division by the parameter give the first gain \(\operatorname{rank}(\ker J_0\to\operatorname{coker}J_0)\). Iteration handles higher valuations of an arbitrary affine pencil. | Higher normalization may be necessary; the retained actual \(5\times6\times6\) arc has a deficient first normalization even though it eventually spans. |
| 2026-12-04/first-order-block-rank/PROOF.md | Actual off-diagonal first-order Gale blocks have the stated maximal rank when the two group sizes have sum at most the smaller long dimension. A matching of source and receiver blocks gives a global lower bound. | Individual maximal ranks do not prove that several source images in one receiver are independent. |
| 2026-12-08/uniform-satellite-overmark/PROOF.md | Constant relations among actual satellite tangent columns, differentiated after moving both long factors, recover three dimensions per satellite. Disjoint satellite/anchor crosses prove the joint gain. | This construction uses its particular \(3\times2\times2\) dependencies and support separation. It is not a theorem about arbitrary old witnesses or motion of only one long factor. |
| 2026-12-06/common-cluster-first-jet/PROOF.md | A two-axis actual deformation yields an explicitly computed common-cluster gain, with all common parameters retained. | Its common limiting source has an explicit capacity limit; it does not establish heterogeneous receiver independence. |
| 2026-12-06/local-base-jet/PROOF.md | An actual gradient/quadratic criterion gives dominance of a local pencil-ratio map. | Uniform nonvanishing of its displayed augmented minors is not supplied. |

The first two entries already establish the general algebraic legitimacy
of actual source saturation and divided relation columns. A new proof
must supply an actual joint nonzero minor, or exploit additional matrix
structure that makes its calculation exact. The next section does the
latter for the proposed face deformation, but does not supply the minor.

The separate properness argument in
2026-12-08/unrestricted-core-deformation-linear-tail/bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md,
Section 1, transfers a **universal** detector property over every
specified plane in a special kernel to an unrestricted parameter open.
It requires that universal property at the starting tuple; one favorable
plane or unrelated detectors at different common-factor tuples do not
suffice.

## 2. Exact first-order reduction when every new point is pure in the new factor

Let \(A,B,C,F\) have dimensions \(a,b,c,h\), and put

\[
V_0=A\otimes B\otimes C,\qquad V_1=A\otimes F\otimes C.
\]

There are \(r\) old points \((x_i,y_i,z_i)\) whose full tangent spaces span
\(V_0\). Add \(K\) points \((u_\alpha,\eta_\alpha,w_\alpha)\) with every
\(\eta_\alpha\in F\). All vectors defining points are nonzero.
Keep all \(x_i,z_i,u_\alpha,\eta_\alpha,w_\alpha\) fixed and make the
actual deformation

\[
y_i(\tau)=y_i+\tau f_i,\qquad f_i\in F.
\tag{1}
\]

Some \(f_i\) may be zero. Use the literal tangent columns, without
independently varying the columns belonging to the same point.

Let \(O=\bigoplus_{i=1}^r(A\oplus B\oplus C)\). The old tangent map is
\(J_{\rm old}:O\to V_0\), and it is surjective. Define

\[
C_f((a_i,b_i,c_i)_i)
 =\sum_i(a_i\otimes f_i\otimes z_i
                +x_i\otimes f_i\otimes c_i).
\tag{2}
\]

The \(B\)-arm columns have zero derivative. Let \(Q:D_Q\to V_1\) collect
the old \(F\)-arms and the new \(A,F,C\)-arms. It is constant in \(\tau\).
Let \(S=\bigoplus_{\alpha=1}^K B\) and

\[
N:S\longrightarrow V_0,\qquad
N((b_\alpha)_\alpha)=
 \sum_\alpha u_\alpha\otimes b_\alpha\otimes w_\alpha .
\]

These are precisely the new old-\(B\)-arm columns. Thus the full actual
matrix, in the row decomposition \(V_0\oplus V_1\), has the form

\[
J(\tau)=
\begin{pmatrix}
J_{\rm old}&0&N\\
\tau C_f&Q&0
\end{pmatrix}.
\tag{3}
\]

Choose a constant right inverse \(R:V_0\to O\) of \(J_{\rm old}\) and
write \(O=R(V_0)\oplus Z\), where \(Z=\ker J_{\rm old}\). Eliminate the
old-face components of the \(S\)-columns using \(R N\), then eliminate
the lower entries under the \(R(V_0)\)-columns. The remaining lower
matrix is

\[
[\,Q,\ \tau C_f|_Z,\ -\tau C_fRN\,].
\tag{4}
\]

For every \(\tau\ne0\), divide the last two column blocks by \(\tau\).
Consequently, with \(\pi:V_1\to V_1/\operatorname{im}Q\),

\[
\boxed{
\operatorname{rank}J(\tau)=abc+\operatorname{rank}Q+
\operatorname{rank}
 [\,\pi C_f|_Z,\ -\pi C_fRN\,],\qquad \tau\ne0.
}
\tag{5}
\]

The last image is exactly that of
\(\kappa_f=\pi_{\operatorname{coker}J(0)}
J'(0)|_{\ker J(0)}\). A different right inverse changes \(RN\) by
a map into \(Z\), so the image and rank in (5) are intrinsic.

Thus **no higher Schur order can rescue a failed first-order map in
this particular family**. Its rank is constant for all nonzero
\(\tau\). This is stronger than the retained arbitrary affine-pencil
criterion and is consistent with the latter's higher-order examples,
which do not have the structure (3).

The condition that all new \(B\)-factors lie in \(F\) is essential for
this calculation. New points with nonzero old-\(B\) tails generally
destroy the zero blocks used above. If \(K\le h\), independent generic
new \(B\)-factors can be placed in a suitable complementary \(F\) by a
change of splitting; this observation by itself supplies no surjectivity
of \(\kappa_f\).

## 3. Two same-factor constraints on the new map

### 3.1 Common shears are ineffective

Let \(Y:\mathbb C^r\to B\) have columns \(y_i\), and let
\(d=\operatorname{rank}Y\). If \(f_i=\phi(y_i)\) for one linear
\(\phi:B\to F\), (1) is induced by the invertible common shear

\[
G_\tau(b+f)=b+f+\tau\phi(b).
\]

This shear fixes all new pure-\(F\) points and sends the entire old tuple
to its deformed tuple. It preserves the rank of the full tangent span.
By (5), \(\kappa_f=0\).

Therefore the linear family \(f\mapsto\kappa_f\) factors through

\[
\operatorname{Hom}(\mathbb C^r,F)/
 \{\phi Y:\phi\in\operatorname{Hom}(B,F)\}
 \ \simeq\ \operatorname{Hom}(\ker Y,F).
\tag{6}
\]

The ineffective velocity space has dimension \(hd\), and the quotient
has dimension \(h(r-d)\). These are dimensions of the parameter space,
not upper bounds on the rank of any one matrix \(\kappa_f\).

Old fullness does **not** always force \(d=b\): if the products
\(x_i\otimes z_i\) already span \(A\otimes C\), the old \(B\)-arms can
span the whole ambient space even with all \(y_i\) equal. If \(r<ac\),
fullness does force \(d=b\), since projection onto
\(A\otimes(B/\operatorname{im}Y)\otimes C\) would otherwise require
at most \(r\) products to span \(A\otimes C\). Generic spanning may
also be imposed explicitly.

### 3.2 Moving few labels has a rank capacity

Suppose only \(m\) of the \(f_i\) are nonzero. Formula (2) gives

\[
\operatorname{im}\kappa_f
 \subseteq \pi\left(
 \sum_{i:f_i\ne0}
 A\otimes f_i\otimes z_i+
 x_i\otimes f_i\otimes C\right).
\]

The summand for label \(i\) has dimension \(a+c-1\), and its radial line
\(x_i\otimes f_i\otimes z_i\) already belongs to the old \(F\)-arm
subspace in \(Q\). Therefore

\[
\boxed{\operatorname{rank}\kappa_f\le m(a+c-2).}
\tag{7}
\]

If \(q=\dim(V_1/\operatorname{im}Q)>0\), completion within (1) requires
\(m(a+c-2)\ge q\). The retained full-face estimate gives
\(q\ge[hac-hr-K(a+c+h-2)]_+\), which can be substituted as a weaker
necessary condition. Neither (6) nor (7) proves that the remaining
velocities attain maximal rank.

## 4. Primary differential-Horace and tangent-space sources

**Alexander–Hirschowitz.**
[J. Alexander and A. Hirschowitz, *An asymptotic vanishing theorem for
generic unions of multiple points*](https://arxiv.org/pdf/alg-geom/9703037v3),
Sections 8–9, Proposition 8.2 and Proposition 9.1.
For vertically graded local models and specified slices, Proposition 9.1
requires vanishing of both the differential trace on a Cartier divisor
and the differential residual for the line bundle twisted by its
negative. Proposition 8.2 is the underlying formal linear-system
injectivity statement. The proof intersects genuine embedding opens;
it does not assign unrelated slice coefficients.

For a double point with normal coordinate \(t\), its ideal is
\(\mathfrak n^2+\mathfrak n t+(t^2)\). Slice zero gives a double trace
and simple residual; slice one gives a simple trace and a double
residual contained in the divisor. The paper's asymptotic Theorem 1.1
concerns sufficiently high powers of an ample line bundle. It gives no
automatic conclusion at the fixed Segre multidegree \((1,1,1)\).

**Abo–Ottaviani–Peterson.**
[H. Abo, G. Ottaviani and C. Peterson, *Induction for secant varieties
of Segre varieties*](https://arxiv.org/pdf/math/0607191v3),
Lemma 2.2, Lemma 2.4, Remark 2.5, Definition 3.2, Theorems 3.4–3.5.
Lemma 2.2 gives the three actual tangent arms. Lemma 2.4 computes
restriction and kernel for a factor subspace; Remark 2.5 identifies
their trace/residual interpretation. The induction statements require
the specified two smaller full-plus-partial tangent systems to be
true and both subabundant or both superabundant, respectively.
They do not turn a count of available conditions into independence
of the coupled map (5).

## 5. An explicit limitation of the most direct Horace allocation

This is an independent dimension check, not a general limitation of
differential Horace. Assume \(h=1\), so
\(H=\mathbb P(A)\times\mathbb P(B)\times\mathbb P(C)\) is the factor
hyperplane divisor in the enlarged Segre variety. Put
\(D_0=a+b+c-2\) and \(\sigma=rD_0-abc\).

Try to apply Proposition 9.1 by leaving \(r-m\) old double points on
\(H\), treating \(m>0\) old points as the moving double-point models
with slice index one, and keeping all \(K\) new points away from \(H\).
The trace scheme then consists of \(r-m\) double points of \(H\)
and \(m\) simple points. Its length is

\[
(r-m)D_0+m=abc+\sigma-m(D_0-1).
\tag{8}
\]

Since \(h^0(H,\mathcal O_H(1,1,1))=abc\), the required trace vanishing
is impossible when \(\sigma<m(D_0-1)\). In particular this direct
allocation fails for every \(m>0\) if the old problem is perfect.
This is a failure of the stated sufficient geometric allocation;
it neither rules out a different allocation nor rules out the formal
Proposition 8.2 applied to the actual restricted linear system.
For \(h>1\), the old face is not a divisor and additional intermediate
choices would be necessary.

## 6. Exact remaining task

For the pure-new-factor construction, the sufficient and necessary
completion target is now the **same actual** map in (5):

\[
[\,\pi C_f|_{\ker J_{\rm old}},\ -\pi C_fRN\,]
 \longrightarrow V_1/\operatorname{im}Q
\quad\text{is onto}.
\]

Its source relations, \(R\), \(N\), \(Q\), and all terms in \(C_f\)
come from one tuple of rank-one factors. The new \(K b\) old-factor
columns do not supply freely chosen quotient vectors. The retained
jet machinery and the cited Horace results justify suitable
deformations after their rank hypotheses are verified; they do not
verify this all-format nonvanishing hypothesis.

No numerical enumeration, new certificate, or theorem asserting the
surjectivity of this map is claimed in this review.
