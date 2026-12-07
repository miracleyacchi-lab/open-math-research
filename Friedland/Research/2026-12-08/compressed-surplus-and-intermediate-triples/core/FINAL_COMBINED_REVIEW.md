# Final independent review of the combined continuation

2026-12-08 JST. Reviewed the complete `../PROOF.md`, the two arithmetic proofs, the geometric sources, and the recorded exact-control metadata. No new numerical rank scan or broad arithmetic scan was run for this review.

**Conclusion: the combined mathematical argument passes this review.** The actual shared-factor construction, restricted-core repairs, two parity orientations, uniform start bounds, graph partial theorem, and bounded-factor quantifiers agree. The original assigned parent remains open outside the proved ranges, as the report states.

The main proof snapshot reviewed after its dual-vector and conormal-dimension wording fixes has SHA256
`1035e25638297dc2e08e8fa29c2b9000a5314eba872480f2fd3ffaf425bbf5f1`.
Later bibliographic or presentation updates need not change the conclusions below.

## 1. The core and compressed detector

The tensor-sector identity is exact at every tuple, not a generic parameter count. Its transfer to expected rank correctly separates central tangent rank from the three pair-product ranks. The balanced pair criterion includes t=0 and the separately truncated t=1 case. Its hypotheses prevent all truncations and make the required central count subabundant.

The compressed homogeneous construction uses one five-slice nu3 gadget, gamma-1 ordinary three-slice star gadgets, and disjoint E-pair blocks. Each E-pair block kills four actual E variables and has zero detector right-hand side. The total counts are `a0=3gamma+2`, `k0=(5gamma+3)/2`, with surplus gamma. First-factor dependencies are present and are handled by the new core theorem rather than ignored.

Scaling the star variables, p(E), and the four row families gives the stated scalar responses exactly. In the mixed-profile determinant, every cofactor of the five-slice row is a nonzero ordinary Vandermonde determinant. The powers of R are distinct. Choosing one positive integer R outside finitely many roots therefore detects all ideals, with the same named covectors and common marks. The support A0 is independent of R; after R is chosen the named bases are fixed too.

The subsequent generic-core intersection occurs in the same irreducible restricted mark parameter space. It does not identify independent factor choices for different head blocks. The Borel argument uses the actual K at the chosen tuple and the full intrinsic homogeneous-injectivity open. Cross-head determinant opens coexist on the unrestricted pure-block parameter space. Thus a zero residual is for the original tangent map.

## 2. Relaxed-core repairs

All four repaired entries were recomputed from the local pair formulas and exact sector identity:

| a | Actual core value or proved upper bound | q | Width | Expected-count slack | Denominator |
|---:|---:|---:|---:|---:|---:|
|17|975|195|399|60|813|
|21|1841|263|536|14|1091|
|23|2513|359|730|56|1481|
|29|at most5181|576|1167|27|2361|

The first and third central tangent spaces fill their central ambient spaces. For a21, the pair construction gives central rank112, and the rank-seven flattening bound gives the same upper bound, so its core value is exact. For a29 only the sufficient central corank bound24 is used. No assertion of central generic rank696 is needed or made.

Optimal Borel stacking depends on actual `dim K`, not on equality with expected Z. Thus these repairs are legitimate. When a positive residual bound is stated, the combined report correctly distinguishes a restricted-family value or upper bound from the unrestricted generic conormal dimension. At the displayed q values the residual is zero, and each slack is in the interval `[0,denominator)`, proving criticality.

## 3. Surplus choices and both parity transitions

For odd a, the largest odd delta<=a/3 satisfies `a-3delta in {0,2,4}`. In the first and third cases the leading regime is nu1; in the middle case it is nu3. The companion has surplus delta-2. The small expected-core gates and the four repairs supply these levels, with the separately stated a15 choice of leading surplus3 and companion1. Every later smaller positive surplus in its parity class is available.

The exact slack calculation gives

\[
4Z=C-\gamma(2a+\nu-4),\qquad
r(a+2m-2)-am^2=\gamma q-Z,
\]

so criticality is precisely

\[
(\gamma-4)(a+2m-2)<C\le\gamma(a+2m-2).
\]

At an ordinary start, rounding q gives slack less than gamma, which is smaller than the tangent denominator. At every repaired start, criticality is instead checked by the table above. Holding a leading k fixed indefinitely is never used as a substitute for the successive lower-surplus constructions.

The width-one candidate has surplus delta+2 in either orientation. For nu1 to nu3 the block index stays q; for nu3 to nu1 it becomes q+1. In both cases the candidate is critical exactly before the direct companion becomes available; at the switch it is one point too large and is replaced. The endpoint indices in the arithmetic proof agree, including the a15 transition from last bridge source q625 to the direct target index627.

The old-point capacity is independent of this ceiling test and is also satisfied. For the starts here, `delta<=a/3` implies

\[
Z/\delta\ge(3a^2-14a+13)/4>s^2,
\qquad s=(a-1)/2.
\]

Both displayed border budget gaps are consequently positive. Repaired bounds only increase the starting q. This checks that the parity argument invokes an actual available border theorem throughout.

One presentation clarification was requested and has been applied in the arithmetic companion: after Z is defined as a scalar, the upper endpoint for gamma>4 is written explicitly as

\[
\left\lceil\frac{Z+E_\nu}{\gamma-4}\right\rceil-1,
\qquad E_\nu=2a+\nu-4,
\]

rather than the formerly ambiguous expression `ceil(Z(gamma-4)/(gamma-4))-1`. Equivalently one may write `Z_nu(gamma-4)` in the numerator. The underlying formula and all communicated endpoints use the correct interpretation. The separately requested s=1,e=0 endpoint clarification in the graph theorem has also been applied.

## 4. The two concise uniform bounds

For the nonspecial axes, rounding to the leading parity gives

\[
L<\frac{3a(a-2)^2}{2(a-4)}-\frac{a-2}{2}+2
=\frac32a^2-\frac a2+9+\frac{24}{a-4}.
\]

The difference from `2a^2` factors as

\[
\frac{(a-1)(a-6)(a+4)}{2(a-4)}>0\quad(a\ge13).
\]

All five separately stated numerical starts are also below `2a^2`. Thus the all-width statement for every odd a>=13 and m>=2a^2 follows.

For a>=21, the correction `-a/2+9+24/(a-4)` is negative: at21 it is `-3/34`, and its derivative is strictly negative thereafter. The repaired starts with a>=21 are independently below `3a^2/2`. The remaining a17 and a19 starts are399 and541, below433.5 and541.5 respectively. Hence the stronger statement

\[
a\ge17\text{ odd},\quad m\ge\lceil3a^2/2\rceil
\quad\Longrightarrow\quad\operatorname{Spans}(a,m,R_a(m))
\]

is justified without new geometry. No stronger assertion for a13 or a15 is inferred from this numerical inequality.

## 5. Intermediate graph theorem and global allocation

The exact family `b=2s+e,t=3s,c>=max(b,3s)` is correct for every s>=1,e>=0. The own marked C columns are independent. The annihilator in each B pair is a graph of a simple-spectrum operator on A*. The actual x factors are eigenvectors of the dual operator on A; this distinction is correctly fixed in the integrated proof.

Each foreign marked column gives a line. The displayed ordered-pair witness proves its three first-coordinate projections independent. Every such condition is a nonzero rational minor on the same irreducible eigenbasis/eigenvalue space; clearing the basis determinants and taking their product supplies simultaneous own parameters. No independent choice of residual matrix spaces is made.

In each singleton B coordinate, the three marked columns lie in three planes whose normals are a basis. Both proposed two-probe coefficient choices work: the main text uses `(1,1,1)` and three distinct coefficients; the detailed proof uses `(1,1,0)` and `(0,1,1)`. In either case the coefficient kernel has all coordinates nonzero, the first probe has rank3, and the two together have rank6. Thus every prefix, including a prefix ending halfway through such a tile, has optimal rank. All other tiles have disjoint actual B/C supports.

The resulting exact conormal is

\[
[3bc-3s(b+c+1)-3E]_+.
\]

It is not a universal interpolation formula for other intermediate t. The known skew-sector counterexamples do not satisfy this family's hypotheses. The endpoint s=1,e=0 is an already overmarked-boundary case and is harmless.

The allocation theorem uses r=ns actual full points, with ds own points in each d-dimensional first summand. All outside long factors remain free for any one target group's witness. The local minors therefore coexist in the same actual-factor parameter space. This proves the global span statement and the critical-divisibility corollary.

The arithmetic parametrization with k in `{0,1,2}` follows because the ceiling slack is `m k` and `2m<a+2m-2<3m`. The formulas for m, the odd divisor form, and the parity condition are consistent. The perfect family has slack zero, so full tangent dimensions do add directly; selecting fewer points proves the stated lower secant dimensions, without an identifiability conclusion.

The two propagated slack formulas are exactly `j(a-2)` and `a(s+j)`. Their strict endpoints agree with the denominators. The old width-two border threshold is preserved when `(m,r)` increases by `(2,a)`, so using width-two propagation also outside a critical interval does not lose its capacity hypothesis. The stated width-one budget is nonnegative.

## 6. Bounded factors, generic rank, and controls

The polynomial minor is taken from the original Jacobian, not from a rationally eliminated Schur matrix. Each entry has degree two, so an N-by-N minor has individual degree at most2N. The product-grid root bound therefore gives fixed integer factors in `Fin(2N+1)`. Only the tangent preimage depends on the subsequently quantified tensor T. This is the required quantifier order.

Surjectivity of one derivative implies dominance of the rank-r polynomial parametrization. Its constructible image contains a nonempty open, while the r-1 parameter image has smaller dimension at the critical ceiling. This proves the claimed generic rank; it does not say every tensor has that rank.

The recorded root JSON files contain exactly18 literal equation cases and5 central tangent cases, both marked PASS, with the scope flags `finite_controls_only=true` and `formal_lean_checked=false`. The literal checker constructs original radial and mixed equations, includes core-tail correction terms, and checks the genuine homogeneous rank before the residual rank. The central checker constructs all original central tangent columns and actual pair-product lists. Its import from the literal checker supplies only the modular elimination routine and prime. These finite controls are consistent with the derivation; the symbolic proofs and common-open argument are what establish the uniform statements.

No unresolved mathematical gap was found in the reviewed combined range. The unproved remaining parent, the structural allocation obstruction, the lack of geometric Lean verification, and the limited literature-priority scope are all retained correctly.
