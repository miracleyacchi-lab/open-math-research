# Exact critical square tail from the linear surplus theorem

2026-12-08 JST. This is a mathematical continuation of the frozen square-root
tail, not a Lean verification or a solution of the whole assigned parent.
All spaces are over the complex numbers. The new geometric input is
`../ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`; its proof and scope must be
read together with this arithmetic corollary.

## 1. Predicate, exact point count, and the new threshold

For integers `a,m,r`, write \(\operatorname{Spans}(a,m,r)\) if there are
fixed triples \((x_t,y_t,z_t)\in\mathbb C^a\times\mathbb C^m\times\mathbb C^m\)
for \(1\le t\le r\) such that

\[
\sum_{t=1}^r\bigl(
\mathbb C^a\otimes y_t\otimes z_t+
x_t\otimes\mathbb C^m\otimes z_t+
x_t\otimes y_t\otimes\mathbb C^m\bigr)
=\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m. \tag{1}
\]

The factors are chosen before the tensor represented by the tangent sum.
In particular, (1) retains all three original arms. Define

\[
a=2s+1\ge97,\qquad C=a(a-2)^2,\qquad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\]
\[
G=4\left\lfloor\frac{2a}{5}\right\rfloor-a,
\qquad
Z(g)=as^2-\frac{a+g}{4}(2a-3),
\]
\[
\Theta(g)=\frac{C}{2g}-\frac{a-2}{2},\qquad
M(g)=s+2\left\lceil\frac{Z(g)}{g}\right\rceil. \tag{2}
\]

Here \(g\) is a positive integer satisfying \(g\equiv-a\pmod4\).
The value \(G\) is the largest such integer with \(5G\le3a\): writing
\(g=4k-a\), this inequality is exactly \(k\le2a/5\).

**Theorem 1.** For every odd \(a\ge97\) and every integer

\[
\boxed{m\ge M(G),\qquad m\equiv s\pmod2,} \tag{3}
\]

\(\operatorname{Spans}(a,m,R_a(m))\) holds. Its factors can be chosen
in the original integer grid \(\{0,\ldots,2am^2\}\).

This is a uniform theorem for all the stated dimensions, including every
ceiling carry of the critical point count. It is not an assertion about
only a fixed remainder or a numerical sample.

## 2. Proof with the current critical remainder

For the width in (3) put

\[
q=(m-s)/2,\quad r=R_a(m),\quad k=r-aq,\quad
\gamma=4k-a,\quad D=a+2m-2,\quad\sigma=rD-am^2.
\]

Exact expansion, before any estimates, gives

\[
0\le\sigma<D,\qquad \gamma D=C+4\sigma,
\qquad 4Z(g)=C-g(2a-3). \tag{4}
\]

Consequently \(\gamma\) is the smallest integer of residue \(-a\pmod4\)
which is at least \(C/D\), and it is positive. The last identity in (4)
also shows that \(M(g)\) is the least integer of parity \(s\) at least
\(\Theta(g)\). Thus \(m\ge M(G)\) implies \(D\ge C/G\), and

\[
0<\gamma\le G,\qquad 5\gamma\le3a. \tag{5}
\]

Apply the new full universal detector at this actual value of \(\gamma\).
Its unrestricted mixed-core deformation intersects the expected-rank open.
Indeed \(k\le2a/5\), so the frozen expected-core hypotheses
\(k\le a\), \(k-1\le(s-1)^2\) hold. The core conormal has dimension
\(Z(\gamma)\). Each of the \(q\) actual width-two heads removes
\(\min(\gamma,\text{current conormal dimension})\) dimensions. The exact
remaining budget is

\[
q\gamma-Z(\gamma)=r(a+2m-2)-am^2=\sigma\ge0. \tag{6}
\]

Therefore the final conormal is zero. Finite head and cross-head determinant
conditions can be imposed simultaneously on the common actual parameter
space, by the frozen reconstruction and common-open argument. This proves
(1) at exactly \(r=R_a(m)\).

When a ceiling carry occurs, \(\gamma\) changes and (5) selects another
proved detector. No surplus point is deleted and no old detector is held
fixed beyond its valid interval.

## 3. Explicit size of the improvement

Since \(G=3a/5+O(1)\), equation (2) gives

\[
\boxed{M(G)=\frac56a^2+O(a).} \tag{7}
\]

There is a useful uniform bound with no asymptotic notation. The residue
\(2a\bmod5\) lies between zero and four, so
\(2G\ge(6a-32)/5>0\). Since parity rounding is strictly less than two,

\[
M(G)<\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}+2.
\tag{8}
\]

Polynomial division gives

\[
\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}
=\frac56a^2+\frac{11}{18}a+\frac{277}{27}
 +\frac{4000}{27(3a-16)}
<\frac56a^2+\frac{11}{18}a+11
\]

for \(a>72\). In particular every width of parity \(s\) with

\[
m\ge\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil
\tag{9}
\]

is covered. The exact threshold (2) is usually smaller.

For comparison, the frozen square-root theorem gave
\(a^2-\sqrt2\,a^{3/2}+O(a)\) for this same parity. The new theorem
changes its leading quadratic coefficient from one to \(5/6\).

| \(a\) | previous cap | new \(G\) | previous threshold | new \(M(G)\) | covered parity |
|---:|---:|---:|---:|---:|---|
|97|51|55|8536|7912|even|
|99|53|57|8741|8123|odd|
|101|55|59|8950|8340|even|
|129|71|75|14590|13808|even|
|201|107|119|37096|33346|even|
|501|263|299|236918|208362|even|
|1001|519|599|961928|833390|even|
|10001|5067|5999|98662852|83333890|even|

These are exact evaluations of the proved formulas. They are not the
evidence used to infer the infinite family.

## 4. Opposite-parity widths and contiguous intervals

**Theorem 2.** If \(m\ge M(G)\), \(m\not\equiv s\pmod2\), and

\[
R_a(m)-R_a(m-1)=s+1, \tag{10}
\]

then \(\operatorname{Spans}(a,m,R_a(m))\) also holds.

Put \(u=m-1=s+2q\), \(r=R_a(u)=aq+k\). Since \(G\le3a/5\),

\[
q\ge\frac{Z(G)}G\ge
\frac{5(a-2)^2}{12}-\frac{2a-3}{4}>s^2. \tag{11}
\]

The final strict difference is \((a^2-10a+13)/6>0\). The frozen exact
width-one border with \(l=s+1\) requires
\(2r\ge(a-l)(2u-l+1)\); its excess is

\[
2r-s(2u-s)=2q+2k-s^2>0. \tag{12}
\]

Gluing to the already proved source gives exactly \(r+s+1=R_a(m)\)
points by (10). The nonempty rank opens for the source and this border
are on the same actual factor space.

For completeness the two possible critical increments are precisely
\(s,s+1\). Indeed \(D_u=a+2u-2>a^2-2\), and

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1). \tag{13}
\]

For any admissible \(2<g\le G\), Theorems 1 and 2 imply every integer
width in the contiguous interval

\[
\boxed{M(g)\le m<\Theta(g-2).} \tag{14}
\]

The parity-\(s\) widths follow from Theorem 1. At an opposite-parity
width in (14), its current \(\nu=3\) remainder is the smallest integer
of residue \(a\pmod4\) at least \(C/(a+2m-2)\). It exceeds \(g-2\)
and is therefore at least \(g+2\). The source remainder at \(m-1\)
is at most \(g\); (13) makes the target remainder either the source
plus two or the source minus two. Only source \(g\), target \(g+2\)
is possible. This is exactly the larger increment in (10).

For the top interval the inclusive integer upper endpoint is
\(\lceil\Theta(G-2)\rceil-1\). Examples are
\(7912\le m\le8211\) at \(a=97\),
\(8340\le m\le8633\) at \(a=101\), and
\(833390\le m\le836183\) at \(a=1001\).
The strict upper endpoint in (14) is essential; equality can produce the
smaller increment, which this border does not cover.

The old \(\nu=3\) detector and the frozen both-parity tail remain valid.
Equation (7) is a complete tail for one parity, together with the extra
opposite-parity intervals (14); it is not a complete both-parity tail.

## 5. Original bounded factors and unresolved scope

Let \(N=am^2\). A surjective original tangent matrix has a nonzero
\(N\)-square minor. Every entry is a product of two factor coordinates,
so this one minor has degree at most \(2N\) in each variable. Repeated
univariate interpolation over \(\mathbb C\) implies that it is nonzero
at some point of \(\{0,\ldots,2N\}^v\). The same fixed factors in
that grid give (1). This step uses one original tangent minor; a product
of all auxiliary determinants would have an irrelevant larger degree.

The quantifiers are therefore exactly

\[
\begin{gathered}
\exists x:\operatorname{Fin}(r)\to\operatorname{Fin}(a)
                    \to\operatorname{Fin}(2N+1),\\
\exists y,z:\operatorname{Fin}(r)\to\operatorname{Fin}(m)
                    \to\operatorname{Fin}(2N+1),\\
\forall T\in\mathbb C^{a\times m\times m}\quad
\exists u:\operatorname{Fin}(r)\to\mathbb C^a,\quad
\exists v,w:\operatorname{Fin}(r)\to\mathbb C^m.
\end{gathered}
\]

with the original three-arm identity and exactly \(R_a(m)\) points, as
in assigned source Git blob `bc73a94c5ea4f7cc354ad490763be63b21276e26`.

Still unresolved here are the remaining smaller widths for unbounded odd
\(a\), and opposite-parity widths whose critical increment is \(s\)
and whose remainder exceeds the retained \(\nu=3\) cap. The new paired
nonzero-tail blocks are useful components toward that latter obligation;
their homogeneous and local-response theorems do not yet supply detection
of every large projected ideal. The entire assigned parent remains open.

## 6. Frozen dependencies and checks

The exact border source has original Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb` and is preserved in the baseline.
The preceding arithmetic proof is
`round3/root/SQRT_TAIL_AND_BORDER_BANDS.md`, SHA-256
`52f0cee8e81bf45f893e372c8bc79182d56267eee055ec21c27fefb0e448aca2`.
The unrestricted-core theorem is the pinned `OPENNESS_TRANSFER.md` in
the baseline. The accepted common-parameter source PR186099, including
its author attribution and license, is also preserved there. It supplies
finite simultaneous rank opens after individual nonvanishing has been
proved; it is not being used to assert a missing universal determinant.

`check_linear_tail.py` uses exact integer and rational arithmetic to check
the new cap, equality residues, threshold minimality, current critical
remainders, larger-increment border budgets, and strict interval endpoints.
The proof of the uniform theorem is Sections 1–5, not extrapolation from
those finite controls.
