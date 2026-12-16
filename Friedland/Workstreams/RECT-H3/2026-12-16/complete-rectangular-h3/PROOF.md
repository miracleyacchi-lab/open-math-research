# Complete rectangular H3: coverage, tangent witness, and the inclusive boundary

**Theorem (mathematical proof with exact replay components).** Let \(a,b,c\) be integers with
\[
 4\le a\le b<c\le(a-1)(b-1).
\]
Over \(\mathbb C\) put \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), and \(E=ab-R\). There exist \(R\) lists of factors whose coordinates are in \(\{0,\ldots,2abc\}\) such that the literal sum of their affine rank-one tangent parametrizations is all of \(\mathbb C^{a\times b\times c}\). In particular
\[
 \operatorname{grank}_{\mathbb C}(a,b,c)
   =\left\lceil\frac{abc}{a+b+c-2}\right\rceil .
\]
The strict inequality version supplies exactly the witness in the [official rectangular H3 statement](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). This is an integrated mathematical proof, not a claim of Lean verification, official acceptance, or completion of every other branch of the parent conjecture.

## 1. Exhaustion of the strict range

Use fixed versions named in [DEPENDENCIES](DEPENDENCIES.md). The word "closed" below means a proof of full span of the genuine tangent map, not a necessary dimension estimate.

| First axes | Width | Proof of full critical tangent span |
|---|---|---|
| \(a=4\) | all | FOUR: even two-plane interpolation and the odd paired-label remainder, including their stated boundary inputs |
| \(a=5\) | all | FIVE: proven gates and complete finite complement |
| \(a=6\) | all | SIX: full six-row closure |
| \(a=7,8\) | all | SEVEN: analytic width and exact projected certificates |
| \(a=9,10\) | all | TEN: narrow rank certificates and analytic moving-record flanks |
| \(a=11\) | all | ELEVEN: eight-row core lift and exact enclosed remainder |
| \(a=12\) | all | TWELVE: genuine four-slot geometry and exact enclosed remainder |
| \(13\le a\le24\) | \(b\ge65\) | TWELVE integration, not the twelve-row theorem alone |
| \(13\le a\le24\) | \(a\le b\le64\) | Section 2 below |
| \(a\ge25\) | all | TWENTYFIVE: full width and all third axes |

These ranges partition all admissible \(a,b\). For TWENTYFIVE, the fixed proof splits at \(a=48\); for \(25\le a\le47\) it uses the old full outer-width result or the two sides of \(b=4a\). On the wide side the braid and projective branches split at \(c-L=b\); on the other side the centered lower band ends at \(c=2L-6\) and the marked upper band starts at \(2L-5\). Thus this line does not apply an aspect bound to any omitted range.

## 2. The final small-width complement

It remains exactly to prove the indicated narrow range \(13\le a\le24,\ a\le b\le64\). Take \(c\le L+4\) by the separate short/diagonal and four fixed gap theorems, or \(E\le3b\) by the width-free THIRD theorem. In the complement one has \(c\ge L+5,\ E>3b\).

- **Lower side, \(L+5\le c\le2L-6\):** [LOWER](LOWER.md) exhausts the integer inputs by their critical-rank plateaux. The exact selector checks canonical or divisible cases, reduced tails, cyclic Hall and centered/split tests. The final 31 maximal-\(c\) representatives use [PACKETS31](PACKETS31.md), including genuine charged rows from ordinary dependencies when needed. The key sets are asserted equal in the actual verifier. Projection is only within one fixed \(R\); it never crosses a change in critical rank. No full tensor rank computation is needed in this final lower branch.
- **Upper side, \(c\ge2L-5\) and \(35\le b\le64\):** [UPPER35](UPPER35.md) uses actual dominant recorded quotients and the crossed-cell contact estimates. Its 53,416 exact intervals account for 77,642 strict triples with \(E>3b\).
- **Upper side, \(c\ge2L-5\) and \(a\le b\le34\):** [LOWER34](LOWER34.md) and [EXCEPTIONAL_COLUMNS](EXCEPTIONAL_COLUMNS.md) verify 15,783 intervals accounting for 25,726 strict triples. The 3,031 finite matrices are auxiliary differential matrices for an actual joint record, not ambient full tensor ranks. Their nonsingular minors lift to characteristic zero; the nonempty opens meet on one irreducible product of marked lists. In the local transposed certificate, the \(p=k\) case is checked directly by the stated equations; the scalar statement of MARKED with \(k<a\) is not applied to that local block.

An independently generated exact enumeration of the narrow partition gives 365,855 strict triples: 9,064 short/diagonal, 2,232 first-to-fourth gaps, 224,761 remaining with \(E\le3b\), 26,430 lower, and 103,368 upper. The supplemental [coverage replay](coverage_counts.py) checks those counts and the separate bounded a=25..47, b<4a partition. These counts check exhaustion, not tangent rank.

There is no integer gap at \(2L-6,2L-5\) or at \(b=34,35\). Thus sections 1–2 prove full actual critical tangent span for all strict dimensions.

## 3. The adjacent upper equality

If \(c=(a-1)(b-1)=ab-L-1\), then \(L+c=ab-1\) and \(R=c+1\). Let \(W\) be the span of \(R\) general pair products \(x_t\otimes y_t\) in \(A\otimes B\). For each fixed \(t\) the other \(c\) products generically project to a basis of
\[
 (A/\langle x_t\rangle)\otimes (B/\langle y_t\rangle).
\]
For a witness, choose the pair at \(t\) as the first coordinate pair and the other products as the complementary rectangular coordinate products. These rank tests for each \(t\) are nonempty opens of the same irreducible space of pair lists and hence hold simultaneously. Thus \((x_t\otimes B+A\otimes y_t)+W=A\otimes B\) for every \(t\). The actual tangent sum already contains \(W\otimes C\); modulo it the first two arms at label \(t\) give \(((A\otimes B)/W)\otimes z_t\). General \(z_t\) span \(C\), proving the upper equality in the identical full-tangent form. This is the separate inclusive-boundary argument, not a change to the strict official H3 domain.

## 4. Literal integer witness and the generic-rank conclusion

Fix an admissible triple. The linear map on the velocities at labels \(t\) is
\[
 (u,v,w)\ \longmapsto\ 
 \left(\sum_t
   \big(u_{ti}y_{tj}z_{tk}+x_{ti}v_{tj}z_{tk}+x_{ti}y_{tj}w_{tk}\big)\right)_{ijk}.
\]
The proof above shows that some \(abc\)-square minor of its matrix is nonzero at complex factor coordinates. This minor, viewed as a polynomial in all coordinates of \(x,y,z\), has integer coefficients and total degree at most \(2abc\) because each matrix entry is bilinear in factor coordinates. A nonzero polynomial with degree at most \(2abc\) in each variable cannot vanish on the whole product grid of \(2abc+1\) distinct integers: apply the univariate root bound successively. The factors at a nonvanishing grid point can therefore be represented by Fin \((2abc+1)\) indices. For every \(T\), surjectivity at that point gives the complex velocities required in the official H3 statement.

Finally this linear map is the differential of addition of \(R\) rank-one summands, so its full rank gives dominance and generic rank at most \(R\). Each affine rank-one cone has dimension \(a+b+c-2\). Sums of fewer than \(R\) such cones have image of dimension at most \((R-1)(a+b+c-2)<abc\), ruling out smaller generic rank. These two arguments prove the displayed equality.

**Status.** No admissible strict or upper-equality parameter remains in this coverage proof. The exact replays and the underlying characteristic-zero arguments are distinct. A monolithic Lean formalization, official checker, submission and acceptance are separate and not claimed.
