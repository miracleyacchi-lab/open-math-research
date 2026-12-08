# The one-overflow remainder and the complete lower-surplus range

2026-12-08. This is a separate extension of the now-frozen
`FULL_GAMMA_STAR_CORE.md`; it does not change that note's statement or proof.
All factors and equations have their original meanings. The actual radial
overflow source is Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`,
and the ordinary detector source is Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`, both recorded in
`continuation/SOURCE_MANIFEST.json`.

## 1. The remaining congruence class

Let

\[
a=2s+1\equiv7\pmod8,\qquad a\ge15,\qquad
\rho=s-1,\qquad \gamma=s-2,\qquad k=(3s-1)/4.
\tag{1}
\]

Thus \(4k-a=\gamma\). The core width is \(h=s\), and the mixed long
factors initially equal the same stars as in the full-surplus proof.
There are \(k\) independent mixed first factors.

**Proposition.** Every \(\gamma\)-plane in the actual star-core conormal
admits an injective actual residual detector. The property persists on a
nonempty open of unrestricted mixed tuples and may be imposed together
with expected core rank \(k(a+2s-2)\).

The only new case compared with the ordinary cutoff is a projected Ferrers
diagram with \(\gamma=s-2\) cells. It has only one interpolation overflow.

## 2. Reduction to the one-index first-overflow plane

Use the Borel group fixing the actual mixed first span pointwise, as in
Section 3 of `FULL_GAMMA_STAR_CORE.md`. Its first complement has dimension
\(a-k\ge\gamma\). A fixed \(\gamma\)-plane therefore has its first
covectors in the annihilator of the mixed span. A star-direction cell in
either long factor would force \(\rho+1=s>\gamma\) cells by lower
closure, so every fixed plane is reserved-only.

For a \(\gamma\)-cell lower ideal \(I\), let \(J\) be its long-factor
projection and let \(n=|J|\). If \(n\le s-3\), the pinned ordinary
group/scaling argument has its exact degree hypothesis \(s\ge n+3\)
and supplies all \(\gamma\) detector rows. Its group-capacity condition
\(5\gamma\le3a\) and the first-annihilator dimension bound both hold.

If \(n=\gamma=s-2\), every first index is zero. For Ferrers row lengths
\(\lambda_b\), set \(e_b=\sum_{v<b}\lambda_v\), assign Y powers
\(s+1+e_b\), and assign Z powers \(4+l\) to its columns. These powers fit
the actual inherited tail lists: both used offsets are at most \(s-3\).
The product degrees run once through

\[
s+3,s+4,\ldots,2s=a-1.
\]

All formal scalar coefficients are positive. After rescaling the normal
columns, the actual response space at the roots of \(Q_a(T)=T^a+T-1\)
is

\[
F=\left\langle T^s,T^{s+1},\ldots,T^{a-5},
\ dT^{a-4}-T^{-3}\right\rangle,
\qquad d=c-1,
\tag{2}
\]

where \(c\) is the actual positive first-overflow coefficient. The value
\(d=c-1\) uses that \(s\equiv3\pmod4\) is odd. This is the exact
first-overflow formula, not a formal high-degree substitution.

Multiplying by \(T^3\) gives the independent polynomials

\[
T^{s+3},\ldots,T^{a-2},\quad dT^{a-1}-1.
\]

They have degree less than \(a\), so their node evaluations are independent,
including when \(d=0\). Thus \(\dim F=s-2=\gamma\).

## 3. An infinite range from projective incidence

Take \(\alpha_0=\mathbf1\), \(U=\langle\mathbf1\rangle\), and choose
the \(k\) rows of \(X\) in \(U^\perp\). The actual augmented equations
are

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad P\in F.
\tag{3}
\]

The rank-stratum argument of Section 5 of `FULL_GAMMA_STAR_CORE.md`, now
with \(\ell=1\), has bounds

\[
\begin{array}{c|c}
\text{rank modulo }U & \text{projective dimension bound}\\\hline
4&a+\gamma-1\\
2\text{ or }3&\gamma+7\\
1&5\\
0&\text{empty}.
\end{array}
\]

The last assertion uses that \(1,T,T^2\) are independent node-evaluation
vectors, so \(U\cap DU=U\cap D^2U=0\). Write \(s=4u+3\); then
\(\gamma=4u+1\), \(k=3u+2\), and

\[
2k-\gamma=2u+3.
\]

For \(u\ge3\), equivalently \(a\ge31\),
\(\gamma+7<2k\) and \(5<k\). Every stratum has dimension strictly less
than the number of conditions it imposes on the ordered rows of \(X\).
Therefore generic \(X\) makes (3) injective. The full augmented rank
\(a+\gamma=4k\) also forces \(\operatorname{rank}X=k\).

This is an arbitrary-dimensional proof for the whole infinite progression
\(a\equiv7\pmod8\), \(a\ge31\).

## 4. Exact bases at a=15 and a=23

The script `verify_one_overflow_bases.py` supplies the two smaller dimensions
outside that incidence estimate. It uses integer nodes \(1,\ldots,a\)
and the exact general-node overflow formula from the pinned source, including
all elementary-symmetric corrections. For each dimension it checks every
integer coefficient

\[
1\le c\le\lceil s/2\rceil.
\]

This is a superset of all possible positive coefficients of the final cell
of any of the Ferrers assignments above. All normal columns are rescaled
by their individual nonzero coefficients. The first covector is exactly
\(\mathbf1\), and every row of \(X\) annihilates it.

The run produced ten nonzero \((a+\gamma)\)-square minors, with no retries.
The exact residues, deterministic seeds, minor row indices, and matrix hashes
are in `ONE_OVERFLOW_BASE_CERTIFICATES.json`. The matrices have homogeneous
rank \(a\) and augmented rank \(a+\gamma\).

These are characteristic-zero certificates. Keep the sampled first
\(a-1\) coordinates of each row as integers and set the last coordinate to
minus their integer sum. Evaluate the same exact rational overflow formulas
at the same integer nodes. Their denominators are powers of the nonzero
nodes, all invertible modulo \(1000003\). The nonzero modular determinant
therefore proves a nonzero rational determinant.

All possible fixed ideals are now detected for (1). Independent mixed
first factors and selected annihilator covectors can be transported to the
same fixed ordered tuple. The Borel argument proves the star-core assertion;
the proper relative-Grassmannian argument in Section 8 of
`FULL_GAMMA_STAR_CORE.md` proves its unrestricted mixed deformation. Expected
core rank is available because \(k\le a\) and \(k-1\le(s-1)^2\).

## 5. Consequence: every lower positive surplus at a>=49

For arbitrary odd \(a=2s+1\ge49\), set

\[
G=s-1+(s\bmod4).
\]

For **every** positive integer \(\gamma\) satisfying

\[
\gamma\le G,\qquad a+\gamma\equiv0\pmod4,
\tag{4}
\]

the \(\nu=1\), \(h=s\), \(k=(a+\gamma)/4\) actual head family has the
universal full-\(\gamma\) detector property on a nonempty open of
unrestricted mixed tuples. It can be combined with expected core rank and
the original reconstruction opens.

To check that these cases are exhaustive, write \(j=s\bmod4\). The maximum
\(\gamma=G\) is Theorems 1--2 of `FULL_GAMMA_STAR_CORE.md`. The next allowed
value is \(G-4=s+j-5\). For \(j=0,1,2\), this is already at most
\(s-3\), so every lower value is in the pinned ordinary range. For \(j=3\)
the next value is \(s-2\), exactly Proposition (1); every value below it
is at most \(s-6\), again ordinary. No intermediate remainder has been
skipped.

Thus for (4), with
\(Z=as^2-k(a+2s-2)\), \(m=s+2q\), and \(r=aq+k\), the resulting residual
kernel has dimension \([Z-\gamma q]_+\), and

\[
\gamma q-Z=r(a+2m-2)-am^2.
\]

Full span follows whenever this \(r\) is the original critical count.
This remains a statement with the displayed width parity \(m\equiv s\pmod2\)
and the actual remainder range (4); conclusions for the other parity or a
claimed width threshold require the separate parent arithmetic and the
corresponding detector family.
