# Uniform simultaneous columns for the coupled ten-slice receiver

2026-12-08 JST. This is a characteristic-zero local theorem for the actual
nine-mark coupled block. It treats arbitrary integer exponents in the
stated range, not only sampled monomials. Its use in a full Friedland
cap still requires the global label assignment and actual shared-factor
assembly. No geometric Lean verification is claimed.

## 1. Actual block and statement

Take \(t_i=2^i\), \(1\le i\le10\), and \(D=\operatorname{diag}(t_i)\).
Let \(H_0\) be the row span of

\[
A=e_1+e_2+e_3,\quad B=e_3+e_4+e_5,\quad
C=e_6+e_7+e_8,\quad D_0=e_8+e_9+e_{10}.
\]

Set \(\eta=e_1+e_6\), \(G=\operatorname{span}(H_0,\eta)\), and
\(W=\ker G\), of dimension five. Use \(A,B,C\) as paired mixed
first rows, and add the star row \(2D_0\) and E rows
\(D_0+\eta,D_0-\eta\). The star row is their sum. Thus the star
mixed row span is \(H_0\), the E span is \(G\), and there are exactly
nine actual mixed marks on ten first slices.

On each five-coordinate block use

\[
p=(1,-3/2,1/2,-3/4,1/4),\qquad
q=(1,-5/4,1/4,-5/16,1/16).
\]

They are the kernels of the two consecutive-triple rows together with
their \(D\) and \(D^2\) translates, respectively. Extend these vectors
by zero to obtain \(p^{(0)},q^{(0)},p^{(1)},q^{(1)}\), and put

\[
\mathcal C=[p^{(0)},D^3q^{(0)},p^{(1)},D^3q^{(1)}],
\qquad V=\mathbb C^{10}/\operatorname{im}\mathcal C,\qquad \pi:\mathbb C^{10}\to V .
\]

The E equations force \(p_1=q_1=0\), so this is exactly the radial
image of the actual coupled block. It is independent of the global
exponent \(L\); \(\operatorname{rank}\mathcal C=4\) and \(\dim V=6\).

**Theorem.** Consider at most six distinct cells \((i,n)\), with integer
\(n\ge4\). Cells with the same first index have distinct exponents.
One can choose a vector \(\alpha_i\in W\) for each first index such
that all columns

\[
\pi D^n\alpha_i
\]

are independent, except when there are six cells and all six exponents
are equal. In that exceptional case the images lie in a
five-dimensional subspace and independence is impossible.

This is a local scalar-input theorem. In an original tensor embedding,
the chosen actual long tails must still produce these monomial responses
in their valid no-overflow range; for the usual reserved tails that
includes the additional bound \(n\ge L+2\). The local theorem does not
remove the global long-label or interpolation requirements.

## 2. The monomial images are distinct hyperplanes

On one five-node block the two columns of the radial image are

\[
C_5=
\begin{pmatrix}
1&8\\
-3/2&-80\\
1/2&128\\
-3/4&-1280\\
1/4&2048
\end{pmatrix}.
\]

The ratios of the second column to the first are

\[
8,\quad160/3,\quad256,\quad5120/3,\quad8192.
\]

They are distinct. Therefore any two rows of \(C_5\) form an
invertible minor. The second block differs only by the nonzero factor
\(2^{15}\) in its second column. This proves rank four for
\(\mathcal C\).

For \(z=2^n\), direct calculation gives

\[
\det\left(
\begin{pmatrix}1&1&1&0&0\\0&0&1&1&1\end{pmatrix}
\operatorname{diag}(z^{-1},\ldots,z^{-5})C_5
\right)
=\frac{62(z-8)(z-2)(z-1)(2z-1)}{z^8}.                 \tag{1}
\]

It is nonzero for every \(n\ge4\). The two disjoint five-node blocks
therefore give

\[
\operatorname{rank}(H_0D^{-n}\mathcal C)=4,
\qquad
D^nW\cap\operatorname{im}\mathcal C=0.
\]

Thus \(M_n:W\to V\), \(\alpha\mapsto\pi D^n\alpha\), is
injective, and \(E_n=M_n(W)\) is a hyperplane of \(V\).

There is also a uniform transversality identity:

\[
\ker G\cap\ker(GD^r)=0 \qquad (r\in\mathbb Z,\ r\ne0).           \tag{2}
\]

To prove it, put \(x=2^r>0\), \(x\ne1\). On each five-node chain,
the four equations \(H_0\alpha=H_0D^r\alpha=0\) have the kernel

\[
k_x=(1,-(x+1)/x,1/x,-(x+1)/x^2,1/x^2).
\]

Their rank is four: the minor on the first four columns is
\(-x^4(x-1)^2\), up to the harmless row ordering. On the sum of the
two kernels, the extra rows \(\eta,\eta D^r\) have matrix

\[
\begin{pmatrix}1&1\\x&x^6\end{pmatrix},
\]

whose determinant \(x^6-x\) is nonzero. This proves (2).
In particular the actual E systems at \(r=1,2\) are invertible, as
used in Section 1.

If \(m\ne n\), (2) makes \(GD^{m-n}:W\to\mathbb C^5\)
onto. But \(GD^{-n}\mathcal C\) has rank four. Consequently the
image of \(M_m(W)\) in
\[
V/E_n \simeq
\mathbb C^5/\operatorname{im}(GD^{-n}\mathcal C)
\]
is nonzero. Hence \(E_m\ne E_n\).

## 3. Repeated groups with direct coordinate supports

All vectors below lie in \(W\); this can be checked directly in the
five displayed row equations. Entries not listed are zero.

A single repeated group of any size at most six uses

\[
\alpha=e_1-e_3+e_4-e_6+e_8-e_9.                 \tag{3}
\]

Its support is \(\{1,3,4,6,8,9\}\). The complement contains two
nodes from each five-node chain, namely \(\{2,5\}\) and
\(\{7,10\}\), so \(\pi\) is injective on this six-coordinate
subspace. Distinct exponents give independent columns by the
generalized Vandermonde theorem at positive distinct nodes.

The following additional patterns have the same direct proof:

| Repeated group sizes | First vector | Second vector |
|---|---|---|
| \(2,2\) | \(e_4-e_5\) | \(e_9-e_{10}\) |
| \(3,2\) | \(e_2-e_3+e_4\) | \(e_9-e_{10}\) |
| \(3,3\) | \(e_2-e_3+e_4\) | \(e_7-e_8+e_9\) |

The supports are disjoint, and their union leaves at least two nodes
in each chain. Thus \(\pi\) is injective on the union. Exponents in
different groups may coincide.

Two remaining repeated patterns require a quotient argument rather
than injectivity on the entire union of coordinate supports.

## 4. The pattern four plus two

For the pair choose \(\beta=e_9-e_{10}\). Its two distinct
monomial columns span the images of the two coordinate directions
9 and 10. For the group of four choose

\[
\alpha=e_1-e_3+e_4-e_6+e_7.
\]

In one five-node block the row

\[
\ell=(38,31,17,0,0)
\]

annihilates \(C_5\). It identifies the one-dimensional quotient
remaining after the last two coordinate directions have also been
removed.

Suppose a combination of the four \(\alpha\)-columns lies in the
pair span, and write \(P(T)=\sum_{j=1}^4 c_jT^{n_j}\), where
the \(n_j\) are distinct and at least four. The first block has
support \(\{1,3,4\}\), whose image is injective, so

\[
P(2)=P(8)=P(16)=0.
\]

In the second quotient line the equation is

\[
31P(128)-38P(64)=0.                               \tag{4}
\]

These equations force all \(c_j=0\). Here is an elementary proof valid
for every allowed exponent. Since the matrix is real, it suffices to
rule out a nonzero real relation. Let \(d=\min n_j\) and
\(Q(T)=T^{-d}P(T)\). Its derivative has at most three nonzero
monomial terms, and therefore at most two distinct positive zeros.
The latter root bound follows inductively from Rolle's theorem after
division by the lowest power.

The three roots \(2,8,16\) of \(Q\) already force two derivative
zeros between them. Thus \(Q'\) has no zero on \((16,\infty)\).
Since \(Q(16)=0\), the value of \(Q\) has a constant sign there
and its absolute value strictly increases. Also \(P(64)\ne0\),
since four nonzero monomial terms cannot have four distinct positive
roots. Consequently

\[
\frac{P(128)}{P(64)}
>
\left(\frac{128}{64}\right)^d
=2^d\ge16>\frac{38}{31},
\]

contradicting (4). Therefore the four columns remain independent after
the two pair columns are removed. This proves the pattern \(4+2\)
uniformly, including coinciding exponents between the two groups.

## 5. The pattern two plus two plus two

Use \(e_4-e_5\) for the first pair and \(e_9-e_{10}\) for the
second. Their columns span four independent coordinate images. For
the third pair choose

\[
\alpha=e_1-e_2-e_6+e_7.
\]

After quotienting by the first two pair spans, the two remaining
coordinates are given by \(\ell\) on each five-node chain. Put

\[
f(n)=31\cdot4^n-38\cdot2^n
    =2^n(31\cdot2^n-38).
\]

The projected third-pair column is exactly

\[
f(n)(-1,32^n).
\]

For \(n\ge4\), \(f(n)\ne0\); for distinct exponents \(n,m\),
the determinant is \(f(n)f(m)(32^n-32^m)\ne0\).
This proves the final repeated pattern.

## 6. Singleton groups and completeness

If some first indices repeat, discard singleton groups temporarily.
Sections 3–5 make the repeated columns independent. This is a nonempty
Zariski-open condition in the product of their source spaces \(W\).
For each exponent \(n\) on a singleton, additionally require that the
repeated span \(R\) is not contained in \(E_n\).

Each added condition is nonempty: a repeated group has two distinct
exponents, so one exponent \(m\) differs from \(n\), and
\(M_m(W)=E_m\not\subset E_n\). The product of source spaces is
irreducible, so all these finitely many nonempty opens intersect.
For a choice in their intersection, if \(\dim R=r\), then

\[
\dim\big((E_n+R)/R\big)=5-(r-1)=6-r.
\]

Thus every singleton can supply an arbitrary vector of \(V/R\).
Choose them successively independent.

If all six first indices are distinct and the exponents are not all
equal, select a final hyperplane \(E_n\) and an earlier different
one. Choose a vector from the latter outside \(E_n\), extend to five
independent prescribed-hyperplane vectors, then choose the sixth from
\(E_n\) outside their span. At every intermediate step the span has
dimension at most four, below the dimension of any prescribed
hyperplane.

The eleven integer partitions of six are exhausted by a single repeated
group, the five multi-repeated patterns
\((2,2),(3,2),(3,3),(4,2),(2,2,2)\) after removal of singletons,
and the all-singleton case. For fewer than six cells, add dummy cells
with new first indices and, if needed, a different exponent. The
resulting allowed six-cell instance proves independence for the
original subset.

Finally, six equal exponents force six distinct first indices, and all
their images lie in the same five-dimensional hyperplane \(E_n\).
This proves exactly the stated exception.

## 7. Verification and scope

[verify_ten_local.py](verify_ten_local.py) recomputes the rational
matrices, the determinant (1), the arbitrary-\(r\) kernel identities,
all support memberships, the quotient coefficients 38/31/17, and the
partition coverage. It also checks selected exact integer determinants
as transcription controls. Results are in
[TEN_LOCAL_CHECKS.json](TEN_LOCAL_CHECKS.json).

The all-exponent conclusions follow from the displayed factorization,
the positive-node root argument, and the quotient Vandermonde
determinant; they do not follow from the finite examples.

The original equation and characteristic-zero lifting controls are in
[FIRST_STRIPE_RAW_AUDIT.md](FIRST_STRIPE_RAW_AUDIT.md). The analogous
eleven-slice theorem is
[ELEVEN_LOCAL_COLUMN_THEOREM.md](../relations/ELEVEN_LOCAL_COLUMN_THEOREM.md).
The local six-column theorem completes the needed receiver component
for this actual coupled block. It does not, by itself, certify a global
packing or a new complete Friedland range.
