# Independent audit of the coupled eight-slice receiver

2026-12-08 JST. Reviewed source:
[EIGHT_LOCAL_COLUMN_THEOREM.md](../relations/EIGHT_LOCAL_COLUMN_THEOREM.md),
SHA-256
cbb310a2714ce9ccb3952f13c9aba3438a3460d8c57925e05d05bbf66af73a69.

**Verdict: the local four-column theorem and the stated two
small-projection boundary assemblies pass this mathematical audit.**
This is a paper-proof review, not a geometric Lean verification or a
claim that every remaining case of the original parent is solved.

## Exact maps and dimensions

The seven actual marks have star span \(H\) of dimension three and
E span \(G=H+\mathbb C(e_1+e_6)\) of dimension four. The two
paired rows and the two extra E rows are independent in the required
quotient, and the star row is the sum of the latter two E rows.
Thus the construction has the correct exceptional flag rather than
substituting an unrelated full-rank matrix.

On the five-node and three-node chains,
\(\ker[H;HD^r]\) has one direction on each chain when \(r\ne0\).
The last two equations restrict to
\(\left(\begin{smallmatrix}1&1\\t_1^r&t_6^r\end{smallmatrix}\right)\),
with nonzero determinant. This verifies the claimed E-side homogeneous
elimination. The remaining four radial-image columns have rank four,
leaving exactly four residual coordinates.

## Every monomial is onto

For \(x=2^{-n}\), the corrected five-chain minor is

\[
62x^4(x-2)(x-1)(2x-1)(8x-1).
\]

It has no zero for \(n\ge4\). After this block is eliminated, the
three-chain minor is

\[
\frac{T^{3-2n}}2\,x(17-31x),\qquad T=64,
\]

which is nonzero already for \(n\ge1\). Hence
\(GD^{-n}C\) is invertible for \(n\ge4\), and
\(M_n:W\to V\) is an isomorphism. The reviewed revision corrects
two earlier explanatory transcriptions: the first column-factor zeros
are \(n=0,-1\), and the two geometric bases have ratio 32.
Neither correction changes the asserted \(n\ge4\) range.

## All repeated-index patterns

The four-column construction uses five-chain coordinate directions
1, 3, and 4, whose complementary minor is \(-3052\), together
with the high three-chain quotient. A dependence gives

\[
P(2)=P(8)=P(16)=0,\qquad31P(128)-38P(64)=0 .
\]

The proof's Rolle argument is sufficient for arbitrary exponents:
after dividing by the lowest power, the derivative has at most two
positive zeros, already forced between the three displayed roots.
Beyond 16 the normalized polynomial has constant sign and strictly
increasing absolute value. The ratio at 128 and 64 therefore exceeds
\(2^{n_{\min}}\ge16>38/31\), a contradiction. Real coefficients
suffice because the dependence matrix is real.

For the two-plus-two pattern, the first pair spans the full indicated
two-coordinate quotient. The remaining two coordinates are exactly
\(f(n)(-1,32^n)\), where
\(f(n)=31\cdot4^n-38\cdot2^n>0\). Distinct exponents give a
nonzero two-by-two determinant. The three-plus-one pattern has an
injective three-coordinate support with complementary minor 2046.
All singleton additions follow from the established isomorphism
\(M_n:W\to V\). These exhaust the five partitions of four,
including four equal exponents at four different first indices.

The order of the two chains matters for the displayed root-ratio
argument: the five-node chain has the lower nodes and the three-node
chain has the higher nodes. The reviewed source uses that order.

## Boundary arithmetic and assembly scope

With \(B=(a-\gamma)/4\) and
\(d=(9\gamma-5a+4)/8\), the two stated assemblies have:

| \(d\) | Blocks | First dimension | Residual dimension | Common reserve |
|---:|---|---:|---:|---:|
| 0 | \(8+(B-1)\cdot9\) | \(9B-1\) | \(5B-1\) | \(\gamma\) |
| -1 | \(8+7+(B-2)\cdot9\) | \(9B-3\) | \(5B-3\) | \(\gamma+1\) |

The point counts equal \((3a+\gamma)/4\). The first-row independence
and the flag \(H_0\subset H_1\) survive the direct-sum assembly.
All three local receiver types used here accept every selected cell
pattern within their capacities 4, 3, and 5. Thus the inherited
hierarchical-scaling argument has no forbidden all-equal-exponent
allocation in these two boundary cases. The final generic independence
condition on the first covectors is compatible with
\(\ell\le\delta\).

This validates the source's stated small-projection inside-\(W\)
boundary cases. It does not remove the separate obligations for
large-projection planes, outside-reserve first stripes, or other
blocks whose capacities have an exponent-multiplicity restriction.

## Verification record

The source's
[EIGHT_LOCAL_CHECKS.json](../relations/EIGHT_LOCAL_CHECKS.json)
reports PASS and carries the same paper SHA-256 listed above. Its
symbolic identities and finite controls support the transcription.
This audit independently checked the displayed matrix formulas,
zero-count argument, partition coverage, and boundary arithmetic;
it does not recategorize the finite checks as a proof of all exponents.
