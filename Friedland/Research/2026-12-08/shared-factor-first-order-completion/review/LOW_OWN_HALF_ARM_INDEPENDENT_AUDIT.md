# Independent audit of the low-own-count half-arm theorem

2026-12-08 JST. Reviewed the complete
[local proof](../local/PROOF.md), including its actual cell construction,
the image formula, and the boundary of its range. Result: no mathematical
gap found in the stated local theorem. The theorem does not establish
independence between different first-factor blocks.

## 1. Frozen inputs

| File | SHA-256 |
| --- | --- |
| local/PROOF.md | a665c79932c45399b114c9f573ed1e6fc36ab867bd9a81d9317d95b13260fba1 |
| local/verify.py | 32a541093b3ad612024fcdb7507f567b983e6073629faa820ae588ed764d5d7c |
| local/VERIFICATION.json | 60e40ff0dee0fb095c4dafccf61e942f713b71baf7f975834a7f0e5cb0fb46a2 |

Hashes were computed from the files during this review. The verifier was
read, and its saved report was checked against these hashes. Its execution
was not repeated by this reviewer.

## 2. Normal form and half-arm dimension

The hypotheses \(2\le t<b\le c\) allow both the own long factors and
the distinguished long factor to be made coordinate vectors
simultaneously. Pairwise distinct own first directions and the
distinguished direction give pairwise independent annihilator lines.

The own-only normal dimension is

\[
t(c-t)+t(b-t)+2(b-t)(c-t)=2bc-t(b+c)=D_0.
\]

Adding the distinguished \(C\)-arm kills \(t\) marked cells in its row
and removes one component from each of the \(c-t\) remaining cells,
for \(c\) independent conditions. Its radial arm then kills the one
remaining component at the distinguished cell. With
\(m=b-t-1\) and \(q=c-t\), the resulting space has dimension

\[
N=D_0-c-1=2mq+(t+1)q-1+mt.
\]

These are precisely the free core, row strip, and column strip displayed
in the proof. No generic quotient or missing own-span assumption is
inserted.

## 3. All parity cases in the actual probe construction

Each free-core coordinate pair kills two unrestricted components.
Within either strip, two surviving scalar cells with distinct covector
directions are killed by one actual rank-one probe.

If \(t+1\) is even, only the distinguished column of the row strip has
an odd number of cells. If \(t+1\) is odd, its distinguished column is
even; leftovers in the other columns can be paired using alternating
distinct own rows. The transposed operation handles the column strip.

Both strips leave an odd scalar exactly when \(t\) and \(m\) are odd.
Then \(t\ge3\), so the remaining row-strip and column-strip cells can
use distinct own indices. The final cross probe has two desired cells,
one zero marked-square cell, and one already killed free-core cell.
Its two surviving covector directions are independent.

Single-cell probes are postponed to the end. Thus every prefix of
\(h\) probes removes \(\min(2h,N)\) dimensions. Taking \(h=E-1\)
gives

\[
\dim\ker M_C=[D_0-2E-(c-1)]_+.
\]

The count of possible conditions gives the matching generic lower
bound. Transposing the long spaces proves the \(B\)-half formula.
The baseline and full-promotion dimensions are correctly taken from
the retained exact pair theorem at \((t,E)\) and \((t+1,E-1)\).
Their nonzero-minor opens intersect in the same actual factor space,
so the rank differences in equations (5) are simultaneous.

## 4. Image correlations and the exact boundary

The displayed right inverse \(J:W\to S\) obeys all own tangent and
distinguished radial equations, and its evaluation is the identity.
Its kernel is the normal space of the \(t+1\) fully promoted points.
The direct sum \(S=U\oplus J(W)\) therefore yields, exactly,

\[
\operatorname{im}(M|_K)
=\ker\bigl(W\xrightarrow{TJ}\operatorname{coker}(T|_U)\bigr).
\]

The component formula (17) is the literal evaluation of the cells
placed by \(J\). Its two summands use the same own slopes and the same
external long factors that define \(T|_U\). Nothing in this calculation
makes those quotient coefficients freely variable.

For \(0<f\le b-1\), both projections of the image are injective, so
the stated graph description follows. It gives no automatic
transversality to another block's graph.

The restriction \(t<b\) is essential. At \(t=b\), adjoining the shared
\(y_0\) cannot preserve the coordinate independence used here. The
previous high-own theorem supplies that boundary, with its separate
\(n=2\) branch when relevant. Continuing the capacity \(c-1\) across
this boundary would be incorrect.

## 5. Scope of the exact checks

The verifier assembles all three literal tangent arms and selects the
same distinguished label when appending either half-arm. Its prescribed
probes implement the parity construction. The same integer factors
are reduced at 1009 and 1013, and the second prime reverses both row
and column orders. The report contains 180 prescribed prefixes and
98 fixed actual systems, hence \(180+4\cdot98=572\) exact rank
computations, all passing with no rank-dependent retries.

These checks support transcription of the formulas. The symbolic
cell argument establishes the unbounded local theorem. Neither the
checks nor the theorem establish a general mixed-image direct sum,
and both saved scope flags correctly leave the full conjecture open.
