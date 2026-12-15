# Finite-exception reduction for strict rectangular H3

**Theorem (M).** The official strict rectangular H3 rank bound holds for all but **finitely many triples** \(4\le a\le b<c<(a-1)(b-1)\). Equivalently, there is an absolute \(B_\star\) such that every such triple with \(b\ge B_\star\) has full actual critical tangent rank. The proof below does not compute \(B_\star\), claim an exception exists, or exclude the entire finite remainder.

Set \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\), and \(v=E/b\). We use actual tangent spaces throughout. For the proofs using a hypothetical generic rank defect, let \(m\) denote the dimension of its genuine contact planes, as in the pinned CONTACT_FLAG.

## 1. The first axis is fixed

Fix \(a\ge4\). Suppose there is a sequence of strict counterexamples with \(b\to\infty\). The \(a=4\) case is already closed. For \(a\ge5\), the pinned short-third and diagonal theorems allow us to assume \(t=c-L>0\). By compactness pass to a subsequence with \(c/b\to\gamma\in[1,a-1]\). The critical floor then gives
\[
     v=\frac{E}{b}\ \longrightarrow\ \frac{a}{1+\gamma}
       = 1+\delta,\qquad 0\le\delta\le a/2-1 .
\]

- **\(\gamma=1\).** Then \((a+t)/b\to0\). The [any-first-axis near-diagonal theorem](NEAR_DIAGONAL_ANY_AXIS.md) applies. Its large-\(a\) sector uses the existing three positive-gap papers. At fixed \(a\), bounded gaps use the four-owner theorem; growing sublinear gaps use an exact correction using two accessible nonadjacent pairs of consecutive packet sizes. Thus this end is excluded, including every gap parity.
- **\(\gamma>1,\ 0\le\delta\le 19/250\).** The [five-row theorem](FIVE_ROW.md), §3, applies. Each test is an actual pure-second plane in a quotient by independent radial products. Two Kronecker batches are joined by genuine mixed radial products, rather than by an assumed kernel incidence. The incidence inequality rules out the defect after \(m\to\infty\). That growth is also justified at \(\delta=0\): the archived small normal dimensions and axis-sum theorem force \(E-L>\sqrt b-O_a(1)\) on the remaining sequence; the [old code bound](OLD_CODE_GROWTH.md) with \(\rho=\lfloor b/4\rfloor\) then forces \(H\to\infty\) whenever \(H\le b/8\) (and otherwise this is immediate), hence \(m\to\infty\).
- **\(\gamma>1,\ 19/250<\delta\le1/(a-1)\).** Put \(s=a-2\). The polynomial
  \[
       \Phi_s(\delta)=-1+(s^2+s+2)\delta-(3s+1)\delta^2
  \]
  is positive: at \(19/250\) its minimum for \(s\ge3\) is \(39/6250=0.00624\), and it increases up to \(1/(s+1)\) on the relevant interval. The [nodal gauge improvement](NODAL_GAUGE.md) therefore gives bounded \(m\). The old code growth, with \(\eta=\delta/2>0\) and fixed positive margin in \(\gamma>1\), forces \(m=\Omega_{a,\eta,\gamma}(b^{(a-2)/(a-1)})\), a contradiction.
- **\(\gamma>1,\ \delta>1/(a-1)\).** The [asymmetric nodal argument](ASYMMETRIC_NODAL.md) forces bounded \(m\). Here the eventually strict condition \(\lfloor R/b\rfloor>\gamma\) follows by its stated checks for \(1+\delta<2\) and \(1+\delta\ge2\); an integral limiting \(v\) does not cause a loss, using the collapsed-node part of the argument. The same old-code growth again contradicts bounded \(m\).

Thus for every fixed first axis there exists \(B(a)\) beyond which *all* its admissible \(c\) are covered, even as one approaches either long-third endpoint.

## 2. Finite exception set in the whole domain

Use the previously proved absolute large-first-axis threshold \(a_0\), beyond which every \(b,c\) is covered. Only finitely many \(a<a_0\) remain. For each of them, the previous section leaves only finitely many \(b<B(a)\); strict admissibility then bounds \(c<(a-1)(b-1)\) for that pair. This proves finiteness of the possible exception set. Both \(a_0\) and \(B(a)\) are used here as existence thresholds, so we do not report a numerical list or claim its verification.

As in each input, the actual full Jacobian gives a nonzero square minor with integer coefficients and total degree at most \(2abc\). Coordinatewise interpolation on \(\{0,\ldots,2abc\}\) gives the official witness in every proved format. The logical conclusion is a finite remainder, **not** the unrestricted conjecture.
