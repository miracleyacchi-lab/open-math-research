# Exact critical tail from the square-root surplus extension

2026-12-08 JST. All span statements are over the complex numbers and use the
original three tangent arms. This is a written mathematical continuation;
the whole assigned parent has not been proved or verified in Lean.

## 1. Definitions and dependencies

Let
\[
a=2s+1\ge49,\quad \rho=s-1,\quad C=a(a-2)^2,\quad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]
Write \(\operatorname{Spans}(a,m,r)\) when fixed factors
\(x_t\in\mathbb C^a,y_t,z_t\in\mathbb C^m\), \(1\le t\le r\), satisfy
\[
\sum_t\left(\mathbb C^a\otimes y_t\otimes z_t+
x_t\otimes\mathbb C^m\otimes z_t+
x_t\otimes y_t\otimes\mathbb C^m\right)
=\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m. \tag{1}
\]
The factors are chosen before the tensor to be represented. Put
\[
T_\rho=\min\left(
\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor,
\left\lfloor\frac{\rho-14}3\right\rfloor\right),\qquad
G=\rho+T_\rho-((a+\rho+T_\rho)\bmod4). \tag{2}
\]

The new source [SQRT_SURPLUS_UNIVERSAL_DETECTORS.md](../geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md)
proves full universal actual-head detection at every positive
\(\gamma\le G\) with \(a+\gamma\equiv0\pmod4\). It includes every lower
level. The frozen OPENNESS_TRANSFER.md transfers this to unrestricted
mixed factors, with the expected core dimension used below.

The inherited exact width-one border is EXACT_BORDERS.md, original Git blob
90486327b5579ad4a636ad67c55373fa6623e8bb. The previous both-parity result is
MAXIMAL_SURPLUS_TAIL_COROLLARY.md, SHA-256
5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61.
The old nu3 detector is EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md, original
Git blob 52fb2523512efc953fce06af485ef3be0426ccae. Exact copies and source
hashes are retained in this bundle. The finite checks below verify
arithmetic consequences of these written infinite-family proofs.

## 2. A complete tail for one parity

For an admissible positive \(g\), define
\[
Z(g)=as^2-\frac{a+g}{4}(a+2s-2),\qquad
M(g)=s+2\left\lceil\frac{Z(g)}g\right\rceil. \tag{3}
\]

**Theorem 1.** Every integer
\[
\boxed{m\ge M(G),\qquad m\equiv s\pmod2} \tag{4}
\]
satisfies \(\operatorname{Spans}(a,m,R_a(m))\), including the original
bounded integer factor requirement.

First,
\[
4Z(g)=C-g(2a-3). \tag{5}
\]
Thus \(M(g)\) is the least integer of parity \(s\) at least
\[
\Theta(g)=\frac{C}{2g}-\frac{a-2}{2}. \tag{6}
\]
For a width in (4), write \(m=s+2q\), \(r=R_a(m)\),
\(k=r-aq\), \(\gamma=4k-a\), \(D=a+2m-2\), and
\(\sigma=rD-am^2\). Direct expansion gives
\[
\gamma D=C+4\sigma,\qquad 0\le\sigma<D. \tag{7}
\]
Therefore \(\gamma\) is the smallest positive integer of residue
\(-a\pmod4\) that is at least \(C/D\). Since \(m\ge\Theta(G)\),
\(D\ge C/G\), so \(0<\gamma\le G\). In particular \(k=(a+\gamma)/4\)
is an actual nonnegative point count. Use the new detector at this
current critical remainder.

The expected core has conormal dimension \(Z(\gamma)\), since
\(k\le a\) and \(k-1\le(s-1)^2\). Unrestricted universal detection
and the original cross-head reconstruction leave conormal dimension
\([Z(\gamma)-q\gamma]_+\). The exact budget is
\[
q\gamma-Z(\gamma)=r(a+2m-2)-am^2=\sigma\ge0. \tag{8}
\]
Thus the conormal is zero. A carry changes the remainder and therefore
changes which proved detector is used; it does not retain a fixed \(k\)
past its interval and does not delete an excess point.

## 3. Size of the gain

For \(\rho\ge32\), the quadratic condition alone determines \(T_\rho\).
Indeed its maximum \(t\) is at least six. If \(t=6\), then
\(\rho\ge32>3t+13\); if \(t\ge7\), then
\(\rho\ge t(t-1)+1>3t+13\). Consequently
\[
T_\rho=\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor
=\sqrt\rho+O(1),\qquad
G=\frac a2+\sqrt{\frac a2}+O(1).
\]
Substitute in (6), with parity rounding less than two, to obtain
\[
\boxed{M(G)=a^2-\sqrt2\,a^{3/2}+O(a).} \tag{9}
\]
This is a one-parity threshold. An explicit real upper bound, for odd
\(a\ge67\), is
\[
M(G)<
\frac{a(a-2)^2}{a+\sqrt{2a-6}-11}-\frac{a-2}{2}+2. \tag{10}
\]
Indeed \(T_\rho>\sqrt\rho-1\), and residue rounding loses at most three,
so \(2G>a+\sqrt{2a-6}-11>0\).

The old maximal one-parity cap was \(G_{\rm old}=\rho+(s\bmod4)\).
Since \(T_\rho\ge3\), \(G\ge G_{\rm old}\), and
\(M(G)\le M(G_{\rm old})\). The first strict gain is at \(a=57\).

| a | old maximal cap | G | old one-parity threshold | new threshold | covered parity |
|---:|---:|---:|---:|---:|---|
|57|27|31|3166|2754|even|
|65|31|35|4130|3654|even|
|67|33|37|4257|3793|odd|
|101|51|55|9656|8950|even|
|129|63|71|16450|14590|even|
|201|99|107|40102|37096|even|
|501|251|263|248256|236918|even|
|1001|499|519|1000502|961928|even|

These are evaluations of the proved formulas, not isolated cases used
to infer a uniform theorem.

## 4. Additional widths of the opposite parity

**Theorem 2.** If
\[
m\ge M(G),\quad m\not\equiv s\pmod2,\quad
R_a(m)-R_a(m-1)=s+1, \tag{11}
\]
then \(\operatorname{Spans}(a,m,R_a(m))\).

Let \(u=m-1=s+2q\). Its parity gives \(u\ge M(G)\), and Theorem 1
gives span at \(r=R_a(u)=aq+k\). The geometric range gives \(G<3a/5\).
At the start and at every later source width,
\[
q\ge\frac{Z(G)}G>
\frac{5(a-2)^2}{12}-\frac{2a-3}{4}>s^2, \tag{12}
\]
where the last difference is \((a^2-10a+13)/6>0\).

The inherited exact width-one border with \(l=s+1\) added points
requires \(2r\ge(a-l)(2u-l+1)=s(2u-s)\). Its excess is
\[
2r-s(2u-s)=2q+2k-s^2>0. \tag{13}
\]
The finite actual-factor determinant opens for the old span and border
intersect on their common parameter space. The new span has
\(r+l=R_a(m)\) points by (11).

For the exact alternatives, put \(D_u=a+2u-2\). Equation (12) gives
\(D_u>a^2-2\), and
\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1). \tag{14}
\]
(The inequality \(C<(a^2-2)a^2\) holds for every \(a\ge3\).)
Thus the critical increment is \(s\) or \(s+1\). Theorem 2 uses the
larger increment. It does not add \(s+1\) points when only \(s\) are
available at the target's critical rank.

Equivalently, let \(g=4(R_a(u)-aq)-a\), and use the core width \(s+1\)
to define \(g'=4(R_a(m)-aq)-3a\). Then
\(g'(a+2m-2)=C+4\sigma_m\), with
\(\sigma_m=R_a(m)(a+2m-2)-am^2\), and \(g'\equiv a\pmod4\).
In particular the same smallest-residue characterization applies. Also
\[
g'=g+2\ \Longleftrightarrow\
R_a(m)-R_a(u)=s+1;
\]
the other possibility is \(g'=g-2\).

A contiguous consequence is that, for any admissible \(2<g\le G\),
all integer widths
\[
\boxed{M(g)\le m<\Theta(g-2)} \tag{15}
\]
are covered. The parity-\(s\) widths follow from Theorem 1.
At an opposite-parity width, \(C/(a+2m-2)>g-2\), so its target
remainder is at least \(g+2\). Its source is at least \(M(g)\),
so its source remainder is at most \(g\). Equation (14) forces
source remainder \(g\), target remainder \(g+2\), and the larger
increment. Empty intervals cause no issue.

## 5. The retained both-parity theorem and the remaining gap

Let \(G_3\) be the largest positive integer at most \(s-3\) congruent
to \(a\pmod4\). The old nu3 detector applies whenever an opposite-parity
target's remainder is at most \(G_3\). The frozen argument with
\(G_*=G_3+2\) proves every integer width \(m\ge M(G_*)\), and in
particular every \(m\ge\lceil a^2+9a/2+64\rceil\). It remains valid.
Theorems 1 and 2 add widths below that retained threshold.

The smaller-increment case \(g'=g-2>G_3\) is not closed here.
Passing from core width \(s\) to \(s+1\) raises the free strip column
count from \(a\) to \(3a\); openness on the old fixed-width parameter
space does not control those extra \(2a\) columns. The separate
geometry note records the exact limitation of the old zero-E-tail
construction. No assertion of impossibility for other constructions
is made.

## 6. Reuse of an accepted common-parameter lemma

The accepted source from PR186099 is
[ACCEPTED_SQUARE_REDUCTION_PR186099.lean](../external/sources/ACCEPTED_SQUARE_REDUCTION_PR186099.lean).
Its lemmas ThreeEvenWitness.surjectivity_polynomial and
ThreeEvenWitness.simultaneous_surjectivity give a precise external
counterpart of our finite common-open steps.

At an actual surjective specialization \(M(\lambda_0)\), fix a right
inverse \(B\). Then \(\det(M(\lambda)B)\) is a polynomial with value
one at \(\lambda_0\); its nonvanishing implies surjectivity.
For finitely many actual matrix families on the same parameter space,
the product of their nonzero determinant polynomials is nonzero.
The conditions can therefore hold simultaneously over \(\mathbb C\).

This justifies compatibility of already established finite rank opens,
including (13), the covector/incidence choices, and finite head and
cross-head reconstruction conditions. It does not establish an individual
nonzero determinant before an actual witness or symbolic proof is supplied.
Universal detection of moving subspaces still requires the relative
Grassmannian argument. A finite product does not replace that argument.

The source blob is c4b325ec64071b66d4c9274bd0f28f57507c4220 at commit
16711f9120345d21a65dd6a58f48351f8805c90c in
lefttosolve2/open-math-agents. Acceptance and exact saved bytes are
recorded in the external source manifest. The present geometric proof
has not been translated into a Lean theorem.

## 7. Original bounded-factor quantifiers

Set \(N=am^2\). From a full-span configuration choose one nonzero
\(N\)-square minor of the original tangent matrix. Its entries are
products of two factor coordinates, so its total and individual degrees
are at most \(2N\). Repeated univariate interpolation shows that this
nonzero polynomial cannot vanish on every point of
\(\{0,1,\ldots,2N\}^v\), where \(v\) is the number of factor coordinates.
Some fixed factor tuple in that grid still makes the original matrix
surjective.

This step uses a single original tangent minor, not the product of
every auxiliary determinant, which might have a larger degree.
The result is exactly
\[
\exists x,y,z\in\operatorname{Fin}(2N+1)\quad
\forall T\quad\exists u,v,w
\]
with the original three-arm identity and exactly \(R_a(m)\) points.
No tensor-dependent factor choice is introduced. This agrees with the
parent source blob bc73a94c5ea4f7cc354ad490763be63b21276e26.

The whole parent for every admissible \(m\ge a\) remains open.
The exact new ranges, retained results, and unresolved obligations
are kept separate.

