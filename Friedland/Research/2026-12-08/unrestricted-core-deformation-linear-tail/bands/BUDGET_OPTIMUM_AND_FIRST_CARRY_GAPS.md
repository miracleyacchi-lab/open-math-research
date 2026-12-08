# Exact reserve-budget optimization and the first carry anchors

**Paused working note, superseded as a research direction.** During this
calculation the root identified the unrestricted properness transfer audited
in `UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md`. That transfer leaves
the fixed-support certificate studied here and removes its core defect. This
file is retained only as a restricted-model calculation; its proposed new
detector target is not necessary for the new global tail theorem. The
planned dedicated checker below has not been executed.

2026-12-08 JST. Paper-level consequences of the pinned original head/core
construction. This note proves arithmetic and actual-core rank statements;
it does not assert a new unrestricted tensor defect, a complete proof of the
assigned Friedland parent, geometric Lean verification, or literature priority.
The previous `continuation/` bundle was read without modification.

The source snapshot is `main` commit
`042f31c8f89d9b3c4906a3b42063079875451b36`, ledger
`5922768b7cc4a26b8ca3d50aee2533eca06d16ec`. Exact source paths, Git blob
identifiers, and local SHA-256 hashes are in `SOURCE_PROVENANCE.json`.
In particular, the saturated-core formula and exact width-one/two border
criteria below are inherited results, not claimed discoveries of this note.

## 1. Critical count and the scope of the certificate

Work over the complex numbers, with actual decomposable tensor points and
their original tangent spaces. Let

\[
a=2s+1\ge15,\quad m\ge a,\quad
D=a+2m-2,\quad R=\left\lceil\frac{am^2}{D}\right\rceil,
\quad \sigma=RD-am^2.
\]

For a head/core decomposition put

\[
m=h+2q,\quad k=R-aq,\quad \nu=2h-a+2,
\quad\gamma=4k-a\nu=4R-2am+a(a-2).
\tag{1}
\]

The surplus \(\gamma\) is independent of the chosen core width \(h\).
It satisfies

\[
\gamma D-a(a-2)^2=4\sigma,\qquad 0\le\sigma<D.
\tag{2}
\]

Assume \(0<\gamma<a\) and \(k\ge1\). Since \(\nu\) is odd,
\(4k=a\nu+\gamma>0\) implies \(\nu\ge1\). Consequently

\[
h\ge h_0:=\begin{cases}s,&m\equiv s\pmod2,\\s+1,&m\not\equiv s\pmod2.
\end{cases}
\tag{3}
\]

Reserve a common codimension \(\rho\) in the three core factors, where
\(1\le\rho\le\min(a-1,h-1)\). The mixed supports have dimensions
\(p=a-\rho\) and \(b=h-\rho\), \(b\) in the long factors. Let \(K\)
denote the actual core conormal dimension.

The existing conservative stacking certificate guarantees
\(d=\min(\rho,\gamma)\) residual conditions per head block, when its
actual-factor detector hypotheses hold. It proves full span if
\(K\le dq\). Our negative statements about this certificate mean that
this sufficient inequality cannot hold. If \(\rho<\gamma\), they do
**not** exclude actual head blocks supplying more than \(\rho\) conditions.

## 2. A universal core capacity bound and its exact optimization

The core tangent sum lies in three disjoint tensor sectors. The central
sector has dimension at most \(ab^2\), and the two sectors with one long
factor outside its support have dimensions at most \(\rho k\) each.
Hence, for every actual choice of mixed factors,

\[
\dim T_{\rm core}\le ab^2+2\rho k,
\qquad
K\ge L(h,\rho)
=\frac\rho2\{a(a-2)+2ab-\gamma\}.
\tag{4}
\]

No mixed first-factor independence is needed for this upper capacity bound.
The expression in braces is positive under the stated assumptions.

If the conservative certificate succeeds, (4) forces

\[
m\ge F(h,\rho):=
h+\frac\rho{\min(\rho,\gamma)}
\{a(a-2)+2a(h-\rho)-\gamma\}.
\tag{5}
\]

**Theorem 1.** Even after optimizing over every admissible core width and
every equal reserve, the minimum of (5) is exactly

\[
\boxed{B=a^2+h_0-\gamma+2a[h_0-\gamma-1]_+.}
\tag{6}
\]

For \(\gamma\ge h_0-1\), the minimizer is
\((h,\rho)=(h_0,h_0-1)\) and \(B=a^2+h_0-\gamma\).
For \(\gamma\le h_0-1\), it is
\((h,\rho)=(h_0,\gamma)\), and with \(b=h_0-\gamma\),

\[
\boxed{B=A_b=a^2+2a(b-1)+b.}
\tag{7}
\]

**Proof.** If \(\rho\le\gamma\), (5) is
\((2a+1)h-2a\rho+a(a-2)-\gamma\). For fixed \(h\) choose the
largest allowed reserve, \(\rho=\min(\gamma,h-1)\). The resulting
piecewise affine expression increases with \(h\), and its value at
\(h_0\) is (6).

If \(\rho\ge\gamma\), write \(b=h-\rho\). Then

\[
F=b+\frac{a\rho}{\gamma}(a-2+2b),
\tag{8}
\]

which increases separately with \(b\) and \(\rho\). If
\(\gamma\ge h_0-1\), (8) is at least its value at
\((\rho,b)=(\gamma,1)\), namely \(a^2+1\ge B\).
If \(\gamma\le h_0-1\), then for
\(\gamma\le\rho\le h_0-1\) take \(b=h_0-\rho\).
The result is a concave quadratic in \(\rho\), so its minimum is at
\(\rho=\gamma\) or \(\rho=h_0-1\). Writing
\(r=h_0-1-\gamma\), the second endpoint exceeds the first by

\[
r\left(\frac{a^2}{\gamma}-(2a+1)\right)\ge0,
\]

because \(\gamma\le h_0-1<a^2/(2a+1)\). For
\(\rho\ge h_0-1\), the minimum \(b=1\) increases with \(\rho\).
Both proposed minimizers satisfy the original parity and reserve restrictions.
This proves (6). \(\square\)

Thus varying \(h\), including larger odd \(\nu\), cannot remove a
width with \(m<B\) by the stated certificate. For \(\rho\ge\gamma\)
the \(\gamma q\) row capacity is an actual dimension obstruction for
this restricted construction. For \(\rho<\gamma\), exceeding the
conservative \(\rho\)-row guarantee is a possible route forward.

## 3. Exact core rank in the \(\nu=1\) parity

Set \(h=s\). More generally for this paragraph allow any reserve \(\rho\)
such that the \(k\) mixed first factors are independent in their
\((a-\rho)\)-dimensional support. After a change of first basis, take
them to be \(e_1,\ldots,e_k\). For generic actual long factors,

\[
\boxed{\dim T_{\rm core}
=(a-k)\min(k,b^2)+k\min(b^2,k+2b-2)+2\rho k.}
\tag{9}
\]

Indeed, let \(P\) be the span of the \(k\) marked long-factor products.
It has dimension \(\min(k,b^2)\). In each unmarked first slice the
central tangent space is \(P\). In slice \(i\le k\), it is the sum
of \(P\) and the matrix tangent at its own marked product. The latter
has dimension \(2b-1\), and the other \(k-1\) product classes span
\(\min(k-1,(b-1)^2)\) dimensions in its quotient. This gives the second
minimum in (9). The two exterior sectors have dimensions exactly
\(\rho k\), by first-factor independence. The finitely many generic
conditions coexist on the same irreducible actual-factor space.

This is an elementary specialization of the earlier shared-core rank
calculation (`SHARED_CORE_RANK.md`, Sections 3–4), with no independently
chosen scalar-evaluation rows needed here. The separate transfer warning
in that source is therefore not being bypassed.

Put \(Z=as^2-k(a+2s-2)\). The defect \(\delta=K-Z\) in (9) is

\[
\delta(k,b)=
\begin{cases}
k[k+2b-2-b^2]_+,&k\le b^2,\\
a(k-b^2)+2k(b-1),&k\ge b^2.
\end{cases}
\tag{10}
\]

Both formulas agree at equality. Since (1) implies
\(\gamma q-Z=\sigma\), a full \(\gamma\)-row detector succeeds
exactly when

\[
\boxed{\sigma\ge\delta(k,b).}
\tag{11}
\]

In particular, the saturated case \(k\ge b^2\) has
\(K=as^2-ab^2-2\rho k\). For \(\rho=\gamma\) its start width is
(7). This saturated rank formula was already recorded in
`EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Section 6.2; the unsimplified
notation there should not be mistaken for a missing theorem.

### Exact optimization of the existing \(\nu=1\) certificate

Assume \(\gamma\le s-3\), so the preceding full-\(\gamma\) detector
theorem applies. Put \(b=s-\gamma\) and \(k=(a+\gamma)/4\).
Here \(k<a-\gamma\), so (9) applies with reserve \(\gamma\).

**Theorem 2.** At a critical width in this parity, the existence of a
certificate using the known guarantee \(\min(\rho,\gamma)\), after
optimizing over all \(h\) and all equal reserves, is equivalent to
(11) for the minimal core \(h=s\), reserve \(\rho=\gamma\).
Thus every surviving gap of this certificate in the \(\nu=1\) parity
is explicitly given by

\[
0\le\sigma<\delta\left((a+\gamma)/4,s-\gamma\right).
\tag{12}
\]

**Proof.** If \(k\ge b^2\), (9) attains the capacity bound (4), so
Theorem 1 is exact. If \(b^2\ge k+2b-2\), then \(\delta=0\),
and every critical width already satisfies (11).

It remains to consider \(k<b^2<k+2b-2\). Write
\(w=b^2-k\), so \(0<w<2b-2\). Relative to (7), the exact
continuous start width for (9) is

\[
B+E,\qquad E=\frac{2(a-k)w}{\gamma}.
\tag{13}
\]

All widths are rounded to the required parity only after this inequality.
The partial-saturation inequality gives
\(3a>8b^2-14b+17\), which implies \(a\ge6b-3\) for \(b\ge4\);
for \(b=2,3\) the same conclusion follows from \(a\ge15\).
Thus \(\gamma\ge2(b-1)\) and \(E<2a\).

For \(\rho\le\gamma\), every different choice of \((h,\rho)\)
raises the capacity threshold by at least \(2a\), since a different
core has \(h\ge s+2\). For \(\rho>\gamma\), increasing \(h\)
cannot improve (8). On \(\gamma+1\le\rho\le s-1\), concavity again
reduces the comparison to the two endpoints. Their increments over \(B\) are

\[
E_1=\frac{a(4b-3)}{\gamma}-1,
\qquad
E_2=(b-1)\left(\frac{a^2}{\gamma}-(2a+1)\right).
\]

Use \(E< (3a-\gamma)(b-1)/\gamma\), since \(4k=a+\gamma\).
Subtracting this upper bound from \(E_1\) leaves
\(\{ab+\gamma(b-2)\}/\gamma>0\). Subtracting it from \(E_2\)
leaves \(2a(b-1)^2/\gamma>0\). Reserves \(\rho\ge s\) are still
more expensive by (8). Thus every competing capacity threshold is at
least the exact threshold (13). The already proved full detector attains
that threshold at the minimal core. \(\square\)

Theorem 2 identifies gaps of the stated certificate family. It neither
excludes a stronger detector when \(\rho<\gamma\) nor excludes a
different construction from another part of the research archive.

## 4. Exact first carry gap after the previous near-quadratic band

Use the previous boundary notation

\[
j=s\bmod4,\quad \gamma_0=s-1+j,\quad
m_0=a^2+1-j,\quad
\Delta_0=\frac{(13-4j)a^2+19a+4j^2-22j}{8}.
\]

For \(a\ge11\), its proved same-parity band ends at

\[
m_{\rm end}=m_0+2L_0,
\qquad L_0=\left\lfloor\frac{\Delta_0-1}{\gamma_0-4}\right\rfloor.
\tag{14}
\]

At the next count change put

\[
\gamma_1=\gamma_0-4=s-5+j,\quad b_1=5-j,\quad
k_1=(a+\gamma_1)/4,
\quad B_1=A_{b_1}=a^2+(8-2j)a+(5-j).
\tag{15}
\]

The following interval is forbidden by Theorem 1:

\[
\boxed{m=m_0+2\ell,\quad
L_0+1\le\ell\le(4-j)a+1.}
\tag{16}
\]

Its first width is \(m_*=m_{\rm end}+2\), its last width is \(B_1-2\),
and its number of widths is \((4-j)a+1-L_0\), when positive.
It is nonempty if and only if

\[
3a^2+(-191+76j-8j^2)a-44+30j-4j^2\ge0.
\tag{17}
\]

The first nonempty case in each congruence class is:

| \(a\bmod8\) | \(j\) | First \(a\) | \(b_1\) |
|---:|---:|---:|---:|
|1|0|65|5|
|3|1|43|4|
|5|2|29|3|
|7|3|15|2|

Thus every odd \(a\ge65\) has a nonempty interval (16).
For each fixed congruence class,

\[
B_1-m_* =\frac32a+O(1),\qquad
\#(16)=\frac34a+O(1).
\tag{18}
\]

These are sizes of certificate gaps, not counts of new defects or a
percentage of the original conjecture.

**Criticality check.** At \(m=m_0+2\ell\), the new candidate has slack
\(\sigma_1(\ell)=\gamma_1\ell-\Delta_0\). At \(\ell=L_0+1\),
\(0\le\sigma_*<\gamma_1\). At \(B_1\), direct substitution gives

\[
\sigma_1(B_1)=a(k_1-b_1^2)+2k_1(b_1-1)
<\frac{3a(a+8)}8<a^2.
\tag{19}
\]

Throughout (16) and at \(B_1\), the slack is therefore between zero
and \(D/2\), so \(\gamma_1\) is exactly the critical surplus on
this entire interval. No count valid at one width has been silently
extended beyond its ceiling interval.

For \(j=0,1,2\), the old no-overflow detector applies to \(\gamma_1\).
For every such odd \(a\ge73\), \(k_1\ge b_1^2\), so (16) is
exactly the first gap of the optimized certificate and it resumes at
\(B_1\). The two smaller unsaturated cases with a nonempty gap are
\(a=43\) and \(a=65\): Theorem 2 gives resumption at \(2115\) and
\(4758\), respectively, instead of their capacity bounds \(2111\)
and \(4750\). For \(j=3\), a full detector at
\(\gamma_1=s-2\) is one step beyond the earlier no-overflow hypothesis;
the capacity gap (16) is unconditional, but resumption needs that
additional actual-factor detector.

## 5. The inherited exact padding theorems do not fill this interval

The preceding exact-border source proves

\[
\operatorname{Border}(a,M,1,r,l)
\Longleftrightarrow 2r\ge(a-l)(2M-l+1),
\quad 1\le l\le a\le M,
\tag{20}
\]

and

\[
\operatorname{Border}(a,M,2,r,l)
\Longleftrightarrow 4r+l(a+2M+2)\ge4a(M+1),
\quad4\le l\le a\le M.
\tag{21}
\]

These are actual zero-padding criteria, not arbitrary subspace models.
At every width of (16), the preceding opposite-parity width \(M=m-1\)
has surplus \(\gamma_1+2\), because (19) gives \(\sigma<D/2\).
Consequently the critical increment is \(l=s\), and the difference
between the two sides of (20) is

\[
2R_a(M)-(s+1)(2M-s+1)
=-M-s^2+\frac{\gamma_1+1}{2}<0.
\tag{22}
\]

Thus even an independently known critical span at \(m-1\) cannot be
carried to these widths by literal width-one padding.

At the first width \(m_*\), the critical width-two increment is
\(a-1\). Taking \(M=m_*-2\), the difference in (21) becomes

\[
\gamma_0-(a+2M+2)<0.
\tag{23}
\]

This failure is already a special case of the old exact-border theorem;
it is not a new impossibility result. Inside the new constant-surplus
level, width-two increments are \(a\), and their slack increases.
The required new ingredient is therefore a carry anchor (or a nonpadding
construction), not a separate proof for every subsequent width.

## 6. A precise unbounded detector target at the first carry anchor

Suppose a proposed repair keeps \(h=s\) but reduces the reserve below
\(\gamma_1\), while claiming all \(\gamma_1\) conditions per head.
Write \(\rho=\gamma_1-\eta\), so its long support is
\(b=b_1+\eta\). The \(k_1\) mixed first factors remain independent
on a nonempty open because \(k_1<a-\rho\).

At the anchor \(m_*\), \(0\le\sigma_*<\gamma_1<2k_1\).
For \(b^2\le k_1\), (10) already exceeds \(\sigma_*\): if
\(b\ge2\), it is at least \(2k_1\); if \(b=1\), it is
\(a(k_1-1)>\sigma_*\). For \(b^2>k_1\), (10) gives the exact
necessary-and-sufficient core budget condition

\[
(b-1)^2\ge k_1-1-\left\lfloor\frac{\sigma_*}{k_1}\right\rfloor.
\]

Consequently the smallest possible support for this full-row repair is

\[
\boxed{b_{\min}=1+\left\lceil
\sqrt{k_1-1-\lfloor\sigma_*/k_1\rfloor}\right\rceil,\qquad
\eta\ge b_{\min}-b_1.}
\tag{24}
\]

The floor in (24) is zero or one. Thus the needed overflow satisfies
\(\eta\ge\sqrt{3a/8}+O(1)\); a detector extension with a fixed
number of extra rows cannot handle this unbounded family of anchors.

A simpler sufficient core choice is

\[
b=1+\lceil\sqrt{k_1-1}\rceil,\qquad \rho=s-b.
\tag{25}
\]

It has \(\delta=0\), so the actual core already has the expected rank.
The remaining lemma is concrete: on this same fixed-support mixed
parameter space, prove an actual head-block detector of rank
\(\min(\gamma_1,\dim S)\) for every residual subspace \(S\), with
the original radial/cross-head nonvanishing opens imposed simultaneously.
The established projective Borel argument reduces this to its applicable
finite lower-ideal detector conditions. A uniform proof must allow
\(\gamma_1-\rho\) of order \(\sqrt a\); separately proved
arbitrary-Grassmannian or freely chosen residual rows are insufficient.

There is also a necessary capacity inequality independent of the exact
rank calculation. For a fixed reserve reduction \(\eta\ge0\), even
granting all \(\gamma_1\) rows, the smallest capacity threshold over
\(h\ge s\) occurs at \(h=s\). Relative to \(B_1\), it improves by

\[
\frac{2\eta}{\gamma_1}
(2ab_1+a\eta-2k_1).
\tag{26}
\]

To reach \(m_*\), one must therefore satisfy

\[
2\eta(2ab_1+a\eta-2k_1)
\ge\gamma_1(B_1-m_*).
\tag{27}
\]

This independently forces an unbounded reserve reduction of order
\(\sqrt a\). It explains precisely why finite-overflow repairs can
extend some band endpoints yet still leave the main carry family.

## 7. Verification and limits

The paused plan for `check_budget_gaps.py` was to verify integer identities, the finite
endpoint/residue cases, the core-threshold optimization inequalities,
critical ceilings, and (24), without floating-point arithmetic. Its
proposed output was `BUDGET_GAP_CHECKS.json`; this checker was not created
after the stronger deformation result changed the direction. No fresh dense Jacobian computation, geometric Lean
checking, official submission, or deletion of a point from an
\(R+1\)-point witness was used.

The new progress is an exact account of what the existing conservative
certificate can accomplish, together with the explicit unbounded
detector target (24)–(25). The main unrestricted odd-dimensional parent
remains open at the scope of this note.
