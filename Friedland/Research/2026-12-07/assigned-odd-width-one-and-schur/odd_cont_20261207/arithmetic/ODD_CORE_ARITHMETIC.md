# Uniform arithmetic reductions for odd square formats

2026-12-07. Exact integer identities, a conditional mixed-head reduction,
and a uniform limitation of a different first-factor splitting method.
No extended-core geometry or all-odd rank theorem is inferred from the
arithmetic checks in this note.

## 1. Notation, provenance, and scope

Throughout

\[
a=2t+3\ge5,\qquad m\ge a,\qquad
c=a-2=2t+1,\quad D=2m+c,\quad P=ac^2,
\]

\[
r=\left\lceil\frac{am^2}{D}\right\rceil,\qquad
\sigma=rD-am^2,\qquad 0\le\sigma<D.
\]

For a parity-compatible core \(h\), put

\[
q=(m-h)/2,\qquad r_0=aq,\qquad k=r-r_0.
\]

The established three-dimensional-component partial theorem is
ODD_PARTIAL_RANK.md, Git blob
3720446697855750bc81b038bff530656a2516e7 at commit
65bee6fd98da973b14c42eecf751ac1ca5edb95a, under
Friedland/Research/2026-12-07/assigned-even-closure-odd-curvature-audit/continuation_coupled_rows/.
Its proved range is \(1\le h\le t,\ q\ge1,\ k\ge0\).
The current ledger at that commit has blob
7a4fdc4c785f8d13113191c5d0dd3dcc34d85f1d.

The value \(a=5\) is included to audit small arithmetic boundaries; it is
excluded from the assigned parent. Including it here asserts no new
geometric theorem in that format.

For every \(h\), define the integer

\[
B(h)=h^2-(c-2h)q=\frac{Dh-cm}{2}.
\]

Since \(r_0\) is an integer,

\[
\boxed{\quad k=\left\lceil\frac{aB(h)}D\right\rceil,\qquad
a(B(h)-k)=2k(m-1)-\sigma.\quad}                 \tag{1}
\]

The second equality is signed. In the established range the exact
partial corank is \(a[B(h)-k]_+\).

## 2. The complete lattice of established core choices

Define

\[
q_0=\lfloor r/a\rfloor,\quad k_0=r\bmod a,\quad h_0=m-2q_0.
\]

Then \(q_0\ge1\), \(h_0\ge1\), and \(h_0\equiv m\pmod2\).
Indeed \(m^2>D\) for \(m\ge a\ge5\), giving \(r>a\), while

\[
\frac{am}{2}-\frac{am^2}{D}=\frac{acm}{2D}>1,
\]

so \(r<am/2\) and hence \(h_0>0\).

Every established admissible choice is exactly

\[
\boxed{\quad h=h_0+2j\le t,\qquad
q=q_0-j,\qquad k=k_0+aj,\qquad j\ge0.\quad}       \tag{2}
\]

To prove completeness, \(k=r-aq\ge0\) is equivalent to
\(q\le\lfloor r/a\rfloor=q_0\), and parity then gives (2).
Conversely every core in (2) has \(q\ge1\), since \(h\le t<m\).
In particular, an admissible old core exists if and only if \(h_0\le t\).

Increasing \(h\) by two increases \(B\) by \(D\) and \(k\) by \(a\).
Therefore

\[
(B-k)(h_0+2j)=(B-k)(h_0)+2j(m-1).              \tag{3}
\]

The smallest core is the unique choice minimizing both the number of
marks and the signed partial corank. Larger cores can still be useful
geometrically, but they do not improve this partial dimension alone.

### Exact width limitation of the old range

For \(m\equiv t\pmod2\), the largest old core is \(h=t\).
Its mark count is nonnegative exactly when

\[
m<2t^2+5t+6+\frac8{2t-1}.                     \tag{4}
\]

Thus the last parity-compatible width is

\[
19\ (t=1),\qquad 26\ (t=2),\qquad
2t^2+5t+6\ (t\ge3).
\]

For \(m\not\equiv t\pmod2\), the largest old core is \(h=t-1\)
when it is positive. The exact condition is

\[
\boxed{\quad
m(6t+5)<(t+1)(4t^2-1).\quad}                  \tag{5}
\]

For \(t=1\) no positive old core has this parity, and (5) also fails
for every ordered width \(m\ge a\). Equations (4) and (5) follow by
substituting the largest core into \(aB>-D\), the exact condition
\(\lceil aB/D\rceil\ge0\).

The two old parity ranges are substantially different: their upper
scales are \(2t^2\) and \(2t^2/3\), respectively. In particular, for
\(a=5,7,9\) the opposite-parity inequality admits no ordered width.

### Exact zero-partial-corank condition

At any old admissible core,

\[
B-k\le0
\quad\Longleftrightarrow\quad
k=0\ \text{or}\ (k=1\text{ and }B=1).           \tag{6}
\]

If \(k=0\), the ceiling relation forces \(B\le0\). If \(k=1\),
it forces \(B\ge1\), so \(B-k\le0\) means \(B=1\). If \(k\ge2\),
(1) and \(\sigma<D\) give

\[
a(B-k)>4(m-1)-D=2m-a-2>0
\]

for \(m\ge a\ge5\), ruling out zero partial corank.
Any larger core in (2) has \(k\ge a\), so only \(h_0\) can satisfy (6).

For example this gives an interval, not just two isolated parameter
families. For every \(t\ge3\), take \(h=t\). All parity-compatible widths

\[
2t^2+t-2\le m\le2t^2+5t+6,\qquad m\equiv t\pmod2
\]

already have full partial span at the critical count. At the first width
\(q=t^2-1,k=1\); at the others \(t^2\le q\le t^2+a,k=0\).
This is a consequence of the established theorem and is not a
new-to-literature claim.

## 3. Two extended cores cover every ordered width arithmetically

Choose the first parity-compatible core strictly above \(t\):

\[
h_*=
\begin{cases}
t+1,&m\equiv t+1\pmod2,\\
t+2,&m\equiv t\pmod2.
\end{cases}
\qquad
\nu=2h_*-c\in\{1,3\}.
\]

Then \(q=(m-h_*)/2\) is an integer at least one. With \(h=h_*\),

\[
B=h^2+\nu q,\qquad
4B=\nu D+c^2.
\]

Consequently the exact critical mark count is

\[
\boxed{\quad
k=\left\lceil\frac{a\nu}{4}+\frac{P}{4D}\right\rceil.
\quad}                                                       \tag{7}
\]

For every ordered width,

\[
1\le k\le h^2-1,\qquad
\gamma:=4k-a\nu\ge1.                                         \tag{8}
\]

The positivity is immediate from (7), and \(\gamma>0\) because
\(P>0\). For the upper bound, \(a=2h+1\) when \(\nu=1\), and
\(a=2h-1\) when \(\nu=3\). Direct calculation gives

\[
Dh^2-a(h^2+\nu q)
=2h^2(h-1)+(4h^2-a\nu)q>D.
\]

For \(\nu=1,h\ge2\), after subtracting \(D\) the constant term is
\(2h(h-2)(h+1)+1>0\), and the coefficient of \(q\) is
\(4h^2-2h-5>0\). For \(\nu=3,h\ge3\), the corresponding terms are
\(2h(h-2)(h+1)+3>0\) and \(4h^2-6h-1>0\).
Thus \(aB/D<h^2-1\), proving the integer upper bound in (8).

The extended choices remove every arithmetic obstruction to choosing
nonnegative core marks. This alone does not prove their strip rank.

### The exact missing-old-core regime

The largest old parity-compatible core is \(h_*-2\), whose mark count
would be \(k-a\). Therefore

\[
\boxed{\quad
\text{some old core is admissible}\iff k\ge a.
\quad}                                                       \tag{9}
\]

If \(k<a\), the extended core is the canonical minimum core:
\(h_*=h_0\) and \(k=k_0=r\bmod a\).
Equivalently, the genuinely missing-old-core regime is

\[
P\le\bigl(a(4-\nu)-4\bigr)D.                                  \tag{10}
\]

This follows from \(\lceil a\nu/4+P/(4D)\rceil\le a-1\).
It precisely matches (4) and (5), including their strict endpoints.

Two other useful exact thresholds are

\[
k\le a\iff (4-\nu)D\ge c^2,
\]

\[
\nu=1:\ k\le h\iff D\ge ac,\qquad
\nu=3:\ k>h\ \text{for every width}.                           \tag{11}
\]

Thus the \(\nu=3\) choice intrinsically requires more marks than core
dimension, even in the eventual tail.

## 4. Free strips and the complete budget

The following row counts describe the extended proposal; they do not
assert the needed coefficient rank.

In one width-two head block, a paired first-factor component has \(4h\)
strip variables and \(2(2t+1)=4t+2\) external radial rows. Their difference
is \(2\nu\). The exceptional three-dimensional component has \(6h\)
strip variables, \(6t\) external radial rows, and three own compatibility
rows. Its difference is \(3\nu\). Summing over the \(t\) pairs and
the exceptional component gives exactly

\[
t(2\nu)+3\nu=a\nu
\]

free strip variables per head block, if the pure strip coefficient
matrices have full row rank.

Under that geometric rank hypothesis, after the \(k\) marked first arms,
the partial conormal dimension is

\[
\boxed{\quad a(h^2+\nu q-k).\quad}                            \tag{12}
\]

It is strictly positive by (8). Every marked point has four head
long-arm rows per width-two block, so the number of available head rows
is \(4k\). The surplus over its \(a\nu\) free strips is \(\gamma\ge1\).
Define the signed core budget

\[
U=h^2-k,\qquad Z=aU-2k(h-1).
\]

Then the exact identities are

\[
\boxed{\quad
q\gamma-Z=\sigma,\qquad
4\sigma=\gamma D-P.
\quad}                                                       \tag{13}
\]

Equivalently, the \(q\gamma\) excess head rows plus the \(2k(h-1)\)
core long-arm rows have capacity exactly \(aU+\sigma\).
These identities hold at every width, without a tail hypothesis.
They count capacity; they cannot substitute for the mixed-head rank.

## 5. A genuine core-rank simplification when \(k<a\)

In the missing-old-core regime, \(k<a\), and

\[
U=h^2-k\ge2h-2.                                              \tag{14}
\]

For \(\nu=3\), use \(k\le a-1=2h-2\) to get
\(U-(2h-2)\ge(h-2)^2\).
For \(\nu=1,h\ge4\), \(k\le2h\) gives
\(U-(2h-2)\ge h^2-4h+2\ge0\).
The remaining ordered boundary cases also satisfy (14):
\(a=5,h=2\) has even \(m\ge6\) and \(k\le2\);
\(a=7,h=3\) has odd \(m\ge7\) and \(k\le5\).

Here is a self-contained generic matrix-core rank fact.
Let \(E\) be the span of \(k\) generic marked products in \(h\)-by-\(h\)
matrices, and let \(J_\ell\) be the image of the matrix tangent at mark
\(\ell\) in the quotient by \(E\). Normalize that mark to \(e_1f_1\).
Its matrix tangent has dimension \(2h-1\); the quotient by that tangent
is the bottom-right \((h-1)\)-by-\((h-1)\) matrix space. The other
\(k-1\) marked products have generically independent images there when
\(k-1\le(h-1)^2\), exactly (14). Thus the intersection of \(E\) with
that tangent is just the marked radial line, and

\[
\dim J_\ell=2h-2.
\]

All finitely many conditions coexist on the generic mark space.
Since \(k<a\), the genuine marked first factors \(x_\ell\) can be
linearly independent. The spaces \(x_\ell\otimes J_\ell\) then form a
direct sum, of dimension \(2k(h-1)\).

Accordingly, if the extended pure strip solve leaves the whole core
free as proposed, the mixed core arms have this proved rank and leave
a common core quotient of dimension exactly \(Z\ge0\).
The only remaining rank problem is in the head arms.

## 6. Exact eventual plateaus and parity tails

Set

\[
\kappa=\lceil a\nu/4\rceil,\qquad
\gamma_0=4\kappa-a\nu.
\]

The parity relation between \(h\) and \(m\) gives

\[
\gamma_0=
\begin{cases}
3,&m\text{ even},\\
1,&m\text{ odd}.
\end{cases}
\]

Equation (7) implies the exact stabilization criterion

\[
\boxed{\quad k=\kappa\iff \gamma_0D\ge P.\quad}                 \tag{15}
\]

The first width in the stable plateau of each parity is therefore

\[
\boxed{
M_{\rm odd}=\frac{P-c}{2},\qquad
M_{\rm even}=2\left\lceil\frac{P-3c}{12}\right\rceil .
}                                                            \tag{16}
\]

These are integers of the indicated parity and are at least \(a\)
for every odd \(a\ge5\). The odd endpoint is perfect:
\(\sigma(M_{\rm odd})=0\).
For the even endpoint,

\[
M_{\rm even}=\frac{P-3c+8\epsilon}{6},\qquad
\sigma(M_{\rm even})=2\epsilon,\qquad
\epsilon=
\begin{cases}
1,&a\equiv1\pmod3,\\
0,&a\not\equiv1\pmod3.
\end{cases}                                                  \tag{17}
\]

Indeed \(P-3c\) is divisible by four. Modulo three it is zero unless
\(a\equiv1\pmod3\), in which case it is one; these give residues zero
or four modulo twelve.

For fixed parity in this plateau, \(h,\kappa,\gamma_0,U,Z\) are constant,
and

\[
Z=\frac{P-\gamma_0(2c+\nu)}4,\qquad
q\gamma_0-Z=\sigma.
\]

The first plateau value of \(q\) is precisely \(\lceil Z/\gamma_0\rceil\).

| \(a\) | Last old same-parity width | Old opposite parity in \(m\ge a\) | \(M_{\rm even}\) | \(M_{\rm odd}\) |
|---:|---:|---|---:|---:|
| 5 | 19 | none | 6 | 21 |
| 7 | 26 | none | 28 | 85 |
| 9 | 39 | none | 70 | 217 |

These are arithmetic transition points, not assertions that every
proposed extended construction has the required geometric rank.

## 7. A precise conditional Schur reduction

Fix generic actual core marks and first factors in the missing-old-core
regime. Suppose the extended pure strip coefficient matrices have full
row rank, so the partial conormal is the common \(aU\)-dimensional core
plus \(a\nu\) free strips in each block. Impose the core arms from
Section 5 first; the common core becomes a fixed space \(V\) of
dimension \(Z\).

In head block \(b\), the actual mixed-head matrix has \(4k\) rows and
uses only that block's \(a\nu\) free strips and the common \(V\).
If its strip coefficient submatrix has rank \(a\nu\), row elimination
leaves \(\gamma=4k-a\nu\) actual Schur rows on \(V\).
The original full conormal is zero precisely when the union of these
actual block Schur rows spans \(V^*\).
The numerical requirement \(q\gamma\ge Z\) is automatic by (13),
but their spanning is an additional geometric statement.

### Why the odd plateau reduces to a spanning family of single rows

On the odd plateau, \(\gamma=1\). If, for fixed generic common marks,
the actual one-block Schur row family spans \(V^*\), then \(q\)
independently parameterized blocks have generic combined rank
\(\min(q,Z)\). This follows by successively selecting a row outside
the span of previously selected rows, then taking the nonzero-minor
open. It requires no arbitrary Grassmannian distribution.
Since \(q-Z=\sigma\ge0\), these hypotheses would prove the whole
odd-width plateau, including its perfect endpoint.

On the even plateau, \(\gamma=3\). Merely knowing that all one-block
rows collectively span \(V^*\) safely proves full rank for \(q\ge Z\),
by selecting one useful row per block. It does not prove full rank
already at \(3q\ge Z\): a family of three-dimensional row spaces can
all contain one fixed line and then have combined rank at most
\(1+2q\), despite collectively spanning the ambient space.
The optimal even endpoint therefore needs a genuine joint-rank
statement for those three correlated rows.

The safe spanning-only even tail starts at

\[
M_{\rm even}^{\rm span}=h+2Z
=\frac{P-5c-2\nu_{\rm even}}2,                                \tag{18}
\]

where \(\nu_{\rm even}=1\) or \(3\) according to its extended core.
It is an even integer, is at least \(M_{\rm even}\), and lies
\(2c+\nu_{\rm even}\) below \(M_{\rm odd}\).

All these conditional statements require the one-block spanning
property for a single fixed generic collection of common marks and
first factors. Independently choosing different common marks for
different rows is not sufficient. The actual block parameters and all
cross-head determinant conditions must coexist on the same irreducible
parameter space, as in the existing geometric construction.

Subsequent independent review of EXTENDED_PARTIAL_THEOREM.md establishes
the pure strip surjectivity hypothesis. The companion actual border
proof establishes the homogeneous mixed-head rank for \(a\ge7\) and
\(h=t+1,t+2\). Thus, in that range and \(k<a\), the fixed-core Schur
reduction itself is now a paper-level theorem; the remaining conditional
step is the asserted spanning/rank of the actual Schur row family.
See EXTENDED_PARTIAL_INDEPENDENT_AUDIT.md for the precise review and
the scope correction needed in the initial consequence paragraph.

## 8. A uniform obstruction to pure codimension-one splitting

Consider instead \(A=A'\oplus L\), with \(\dim A'=a-1\) even and
\(\dim L=1\). Put \(r'=r-\ell\) points in \(A'\) and \(\ell\) points
on \(L\), restoring all genuine tangent arms.

The old component receives \(r'\) full tangents in the even format
plus \(\ell\) first arms. The new line component receives matrix
tangents at the \(\ell\) line points and \(r'\) rank-one evaluation
rows from the old points. Its exact generic conormal dimension is

\[
\bigl[(m-\ell)_+^2-r'\bigr]_+.                                \tag{19}
\]

This follows by putting the \(\ell\) generic row and column factors
in bases: their matrix tangent sum leaves the
\((m-\ell)_+\)-square quotient, and independent old products give
generic rank-one evaluations spanning that quotient.
Thus full span requires

\[
r-\ell\ge(m-\ell)_+^2.                                       \tag{20}
\]

The line-point tangents also incur an intrinsic dimension loss

\[
\Lambda(\ell)=\ell(2m-1)-m^2+(m-\ell)_+^2
=
\begin{cases}
\ell(\ell-1),&0\le\ell\le m,\\
\ell(2m-1)-m^2,&\ell\ge m.
\end{cases}
\]

Indeed their new-line matrix tangent sum has dimension at most
\(m^2-(m-\ell)_+^2\), and their old-component first arms have dimension
at most \((a-1)\ell\). Adding all remaining point tangent dimensions
cannot recover this loss. At the critical count it is necessary that
\(\Lambda(\ell)\le\sigma\).

For \(m\ge4\), \(\ell\ge m\) is impossible because
\(\Lambda(\ell)\ge m(m-1)>3m-3\ge\sigma\).
Hence any potentially successful split has \(\ell<m\).

For all \(a\le m\) and \(m\ge5\), (20) forces

\[
\ell>\frac{2m}{5}.                                          \tag{21}
\]

To prove this, \(r<m^3/(3m-2)+1\). The decreasing function
\(g(x)=x+(m-x)^2\) on \(0\le x\le2m/5\) satisfies

\[
g(2m/5)-\left(\frac{m^3}{3m-2}+1\right)
=\frac{2m^3+12m^2-95m+50}{25(3m-2)}>0.
\]

Writing \(m=5+u\), the numerator is
\(125+175u+42u^2+2u^3>0\).
Thus \(\ell\le2m/5\) contradicts \(r\ge g(\ell)\).

For \(m\ge21\), (21) gives

\[
\ell(\ell-1)>
\frac{4m^2}{25}-\frac{2m}{5}\ge3m-2>\sigma.
\]

The displayed middle inequality is equivalent to
\(4m^2-85m+50\ge0\), which is positive at \(m=21\) and increases
thereafter. For \(m=18,19,20\), (21) forces respectively
\(\ell\ge8,8,9\), whose losses \(56,56,72\) exceed
\(3m-3=51,54,57\).

Therefore:

**For every \(a\le m\) with \(m\ge18\), a pure codimension-one
first-factor split cannot give full tangent span at the critical count,
regardless of how its points are allocated.**

This rules out both subabundant and superabundant line allocations in
that particular construction. It remains valid even if the old even
component's augmented tangent system had every independence property
one might hope for. It is a limitation of the split specialization,
not a defect theorem for odd tensors. Perturbing first factors outside
the two summands changes the construction and is not excluded.

## 9. Projection from a larger even factor: a different conditional reduction

For this use of the completed even theorem, assume \(m\ge a+1\).
Let \(b=a+1\) be even and \(r_+=R_b(m)\). At \(r=R_a(m)\) generic
points in the \(b\)-dimensional first factor, let \(W\) be the conormal.
Projection along a line \(L\) onto the \(a\)-dimensional quotient gives
full odd-format tangent span if and only if

\[
W\longrightarrow L^*\otimes(\mathbb C^m\otimes\mathbb C^m)^*
\]

is injective. This is exactly the annihilator condition for
\(T_{\rm even}+L\otimes\mathbb C^m\otimes\mathbb C^m\) to fill the
larger ambient tensor space.

The completed even theorem gives a useful dimension bound:

\[
\dim W\le(r_+-r)(D+1)<m^2\qquad(a\ge9,\ m\ge a+1).             \tag{22}
\]

Delete \(r_+-r\) points from a generic full even tangent configuration;
each deletion loses at most \(D+1\) dimensions. For the strict inequality,

\[
(r_+-r)(D+1)
<m^2+(D+1)-\frac{am^2}{D}\le m^2.
\]

The last step follows from \(am^2\ge D(D+1)\). For fixed \(a\), the
ratio \(am^2/(D(D+1))\) increases with \(m\); at \(m=a\) the difference
is \(a^2(a-9)+9a-2>0\) when \(a\ge9\).

The algebraic strict inequality also holds at \(m=a\), but the completed
even square theorem cannot supply the input span there: its first factor
\(a+1\) would exceed its two long factors \(m=a\). That endpoint needs a
separate source and is not included in this even-based deduction.

Thus this projection route has no dimension obstruction for
\(a\ge9,\ m\ge a+1\). It still requires a genuine contraction
injectivity theorem. A small conormal dimension alone does not imply
it: \(W=U\otimes F\) with \(\dim U=2\) and one fixed matrix \(F\)
has dimension two but every contraction along a first-factor line
has rank at most one. This example only shows why the numerical bound
is insufficient; it is not asserted to be the actual generic conormal.

## 10. Bounded exhaustive arithmetic verification

The independent integer script check_odd_arithmetic.py visits every odd
\(a=5,7,\ldots,31\), every integer width
\(a\le m\le M_{\rm odd}(a)+2\), and every old core \(1\le h\le t\).
This is 54,684 widths and 1,522 admissible old core choices.
It compares direct critical ceilings with all displayed formulas,
checks the entire old-core lattice, both exact old upper boundaries,
both extended parity choices, all sign and saturation inequalities,
the missing-old-core criterion, every eventual-tail transition, and
the special boundaries \(a=5,7,9\).

All checks passed in 0.577 seconds. The arithmetic stream SHA-256 is
d6245dc89261aee13d6699e01c0f49b49411379828670883e3e13f4085a7e4e4.
The exact edge rows and counts are in odd_arithmetic_results.json;
the complete per-axis summary is odd_arithmetic.log.

These finite checks verify the implementation and boundary calculations.
The universal assertions above follow from the written identities and
inequalities. No numerical rank calculation, extended-core geometric
claim, original-parent Lean proof, or official acceptance is made here.
