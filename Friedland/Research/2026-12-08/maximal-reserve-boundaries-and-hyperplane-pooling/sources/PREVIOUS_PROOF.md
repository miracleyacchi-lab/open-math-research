# Compressed common cores, a 2a² square tail, and intermediate triple interpolation

2026-12-08 JST. Research continuation of the original assigned square parent. The results below are mathematical proofs with independent audits and exact finite controls. They are not a Lean kernel verification or a claim that the entire Friedland conjecture has been settled.

## 1. Definitions and the original quantifiers

Work over C. Set

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad [x]_+=\max(x,0).
\]

`Spans(a,m,r)` means that there are r actual triples of factors `(x_i,y_i,z_i)` such that

\[
\Phi((u_i,v_i,w_i)_i)=
\sum_{i=1}^r(u_i\otimes y_i\otimes z_i+
x_i\otimes v_i\otimes z_i+x_i\otimes y_i\otimes w_i)
\tag{1}
\]

maps onto `C^a tensor C^m tensor C^m`. The conormal is the annihilator of the image of (1) in the dual tensor space. Its dimension equals the cokernel dimension, not the dimension of the kernel of the parameter derivative.

The assigned parent is still
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Its pinned statement appears in `sources/ASSIGNED_PARENT_CONTEXT.lean`. Its factors must be fixed bounded integers before the arbitrary target tensor T is quantified. Section 10 proves that the results below have this stronger bounded-witness consequence. No child statement replaces the assigned target.

## 2. Conclusions

### Theorem A: uniform square tail

For every odd integer `a>=13` and every integer `m>=2a^2`,

\[
\boxed{\operatorname{Spans}(a,m,R_a(m)).}
\tag{2}
\]

Both parities of m are included. The sharper sufficient start is as follows. Put

\[
C=a(a-2)^2,\qquad
\delta=2\left\lfloor\frac{a+3}{6}\right\rfloor-1,
\qquad p=\left(\frac{\delta+1}{2}\bmod2\right).
\]

Outside the five entries in the next display, define

\[
\boxed{L(a)=2\left\lceil
\frac{C-\delta(a-2+2p)}{4\delta}\right\rceil+p.}
\tag{3}
\]

Use the following separately justified starts instead:

\[
L(15)=416,\quad L(17)=399,\quad L(21)=536,
\quad L(23)=730,\quad L(29)=1167.
\tag{4}
\]

Then (2) holds for every `m>=L(a)`, and

\[
L(a)<2a^2,\qquad L(a)=\frac32a^2+O(a).
\tag{5}
\]

These are sufficient starts, not claims of the first nondefective widths. The prior continuation had a sufficient tail `m>=3a^2` and sharper leading coefficient `5/2`. Existing results may already cover individual formats below or above these starts.

A stronger concise corollary is available when `a>=17`:

\[
\boxed{a\ge17\text{ odd},\quad m\ge\left\lceil\frac{3a^2}{2}\right\rceil
\quad\Longrightarrow\quad\operatorname{Spans}(a,m,R_a(m)).}
\tag{5a}
\]

It is proved from the same construction, with no additional geometric assumption.

### Theorem B: intermediate three-dimensional partial tangents

Let s,e,c,E be integers with `s>=1`, `e>=0`, `E>=0`, `b=2s+e`, `t=3s`, and `c>=max(b,3s)`. In format `3 x b x c`, take t general full tangents and E general first-factor-only arms `C^3 tensor eta_i tensor zeta_i`. Their generic conormal dimension is exactly

\[
\boxed{[3bc-3s(b+c+1)-3E]_+.}
\tag{6}
\]

A first-factor-only arm contributes three dimensions; it is not an additional full tangent. The theorem includes an infinite part of the intermediate range `b<t<2b-1`, which was not covered by the previously recorded ordinary and overmarked triple statements.

### Corollary C: an infinite square family below the tail

For every odd `s>=3`,

\[
a=2s+1,\qquad m=s(2s-1),\qquad r=sm
\tag{7}
\]

satisfy `Spans(a,m,r)` and `r=R_a(m)`. In terms of a, the width is
`m=(a-1)(a-2)/2`, asymptotically `a^2/2`. This supplies an infinite family below the sufficient tail in Theorem A.

More generally, for any square format with `a>=3`, `m>=a+1`, if `R_a(m)` is divisible by m, the exact pair theorem and (6) prove `Spans(a,m,R_a(m))`.

The proof of (7) is perfect in the dimension-count sense: `r(a+2m-2)=am^2`, and the full tangent spaces form a direct sum. Thus all smaller secants of each such format have their expected dimensions too. No identifiability claim follows from this observation.

## 3. Exact central-core identity and why first-factor independence is unnecessary

Fix direct sums `A=A0+ A1`, `B=B0+ B1`, `C=C0+ C1`, with support dimensions `(p,b,c)` and complementary dimensions `(alpha,beta,eta)`. Place k actual mixed marks in `A0 x B0 x C0`. Let T0 be their central tangent sum. Write P_BC, P_AC, P_AB for the three spans of their pair products. Expanding the three actual tangent arms gives the direct tensor-sector identity

\[
T=T_0\oplus(A_1\otimes P_{BC})
\oplus(B_1\otimes P_{AC})\oplus(C_1\otimes P_{AB}),
\]

with the factors placed in their original order. Consequently

\[
\boxed{\dim T=\dim T_0+
\alpha\dim P_{BC}+\beta\dim P_{AC}+\eta\dim P_{AB}.}
\tag{8}
\]

The generic pair-product ranks are `min(k,bc)`, `min(k,pc)`, `min(k,pb)`. Coordinate products witness these nonempty rank opens, which coexist with any central rank open in the same irreducible factor parameter space. Individual first-vector independence is not necessary.

For equal long support dimension b, positive even p, put

\[
T_* =\max\left(2,\left\lceil\frac{2k}{p}\right\rceil\right).
\]

The exact pair theorem yields the sufficient condition

\[
\boxed{T_*\le b,\qquad b^2-k\ge T_*(b-1)}
\tag{9}
\]

for central tangent rank `k(p+2b-2)` and independence of all three pair-product lists. To prove this, divide the p-axis into p/2 pairs and distribute the k own points as evenly as possible. For a pair with t own points and `k-t` outside first arms, the exact conormal is

\[
f_t=\begin{cases}
2[b^2-k]_+,&t=0,\\
[(b-1)^2-k+1]_+ +[b^2-k]_+,&t=1,\\
[2b^2-2k-2t(b-1)]_+,&2\le t\le b.
\end{cases}
\tag{10}
\]

Condition (9) prevents every truncation, including the special t=1 summand. Summing gives the exact central conormal `pb^2-k(p+2b-2)`. The common-parameter argument uses actual factors and actual outside arms; it does not assign independent abstract residual rows to different groups.

The full proof, necessary capacity bounds, and a counterexample to simply weakening the Borel reserve codimension are in `core/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`.

## 4. Compressing the three-mode detector

Use `a=2s+1`, a shared long core of dimension `h=(a+nu-2)/2`, q two-dimensional head blocks, a pure points per block, and k mixed core points. Here `nu` is 1 or 3, and

\[
m=h+2q,\quad r=aq+k,\quad
\gamma=4k-a\nu,\quad Z=ah^2-k(a+2h-2).
\tag{11}
\]

Reserve gamma covectors in each of the three core factors. All mixed factors lie in their common kernels. The old exact radial equations leave nu homogeneous strip variables per first slice. In nu3 these are the star variable, p(E), and q(E).

The inherited three-slice star gadget has one residual row, annihilating first covector `(1,-1,0)`, and scalar response

\[
P_n^{(1)}=49-304\,2^n\ne0\quad(n\ge0).
\]

The inherited five-slice/four-mark gadget has one residual row, first covector `(1,1,1,1,-1)`, and scalar response

\[
P_n^{(3)}=-19289421+77157684\,2^n-104399496\,3^n
-130834528\,4^n+522204375\,5^n>0\quad(n\ge4).
\tag{12}
\]

Their homogeneous minors are 170 and -42859404288 respectively. The positivity in (12) follows by domination of the last term at n=4, with positive margin 283173923666, followed by decreasing competing ratios to 5^n. These are fixed exact certificates, independently reconstructed in the verifier.

For nu3 use ONE five-slice gadget and gamma-1 three-slice star gadgets. In each ordinary triple add an E-only mark on the first two slices, and pair the third slices across the gamma-1 triples with further E-only marks. Gamma is odd, so these latter pairs exist. An E-only mark on nodes u,v gives

\[
p_u+p_v=up_u+vp_v=0,\qquad
q_u+q_v=u^2q_u+v^2q_v=0,
\]

an invertible four-variable system when the positive nodes are distinct. Its detector right side is zero. Thus all extra E variables are killed, while the old scalar residuals survive unchanged.

The counts become

\[
\boxed{a_0=3\gamma+2,\qquad
k_0=(5\gamma+3)/2,\qquad4k_0-3a_0=\gamma.}
\tag{13}
\]

This replaces the old five-slices-per-row cost. Four-slice/three-mark square padding gadgets reach all later admissible a without changing the surplus. The marked first vectors are allowed to be dependent; equation (8), not their individual independence, controls the central core.

## 5. A nonzero determinant for every Borel ideal

Scale the ordinary triple groups by `rho_g=6^g`, `0<=g<=gamma-2`, and the five-slice group by an initially variable positive R. On disjoint supports let alpha^(g), alpha^(*) be the component first covectors. Define the named covectors

\[
\alpha_i(R)=\sum_{g=0}^{\gamma-2}\rho_g^{\gamma i}\alpha^{(g)}
+R^{\gamma i}\alpha^{(*)},\qquad0\le i<\gamma.
\tag{14}
\]

They span the same fixed unused first-covector space whenever R differs from the ordinary scales. This follows from an ordinary Vandermonde determinant in the numbers `rho_g^gamma,R^gamma`. Their common support kernel A0 is independent of R.

For a size-gamma lower ideal I of index triples `(i,j,l)`, project to the last two indices. This is a Ferrers diagram with row lengths lambda_j. Set `e_j=sum_{v<j}lambda_v` and `d=e_j+l`. The d values in the projection are exactly `0,...,|J|-1`. Give the FIXED long covector slots the pure-tail powers `s+1+e_j` and `4+l`, completing to permutations of the full inherited power lists. The radial divided-difference identity yields the nonzero coefficient

\[
c(e_j,4+l)=\left\lfloor\frac{4+l+(e_j\bmod2)}2\right\rfloor-1.
\]

Its degree fits when `s>=gamma+3`. The weights `w=gamma*i+d` are distinct on I. The actual detector has entries

\[
M_{g,c}=\rho_g^s c_cP_{s+d_c}^{(1)}\rho_g^{w_c},
\qquad M_{*,c}=R^s c_cP_{s+d_c}^{(3)}R^{w_c}.
\tag{15}
\]

Expand the determinant along the last row. It is `R^s sum_c A_c R^(w_c)`. EVERY coefficient A_c is nonzero: its cofactor, after nonzero row and column factors are removed, is an ordinary Vandermonde determinant on the remaining distinct numbers `6^(w_c)`. The powers w_c are distinct. Therefore the determinant is not the zero polynomial.

There are finitely many ideals for each gamma. Choose one positive integer R avoiding their finitely many roots and all node collisions, then freeze R, the covector bases, the support spaces, and the triangular group. Different ideals may use different pure blocks, but they use the SAME marks and covector bases.

For each ideal, freeze its actual block and retain a nonzero minor as an open condition on the restricted mixed marks. All these opens intersect the independently proved central-core rank open. The prior Borel argument then applies: the projective closed locus of universally bad gamma-planes would have a fixed plane; the support shears confine that plane to the fully unused tensor sector, and triangular invariance makes it one of the lower ideals just excluded. Therefore an actual block removes `min(gamma,dim S)` from any residual S.

Stacking q actual blocks sharing the SAME marks gives exact restricted residual `[dim K-gamma*q]_+`. The unrestricted cross-head determinant opens from the pinned original equation proof intersect this stack open. Hence a zero residual is a certificate for the original tangent map (1).

External fixed-point input: J.S. Milne, *Algebraic Groups*, corrected 2022 edition, Corollary 17.3, https://www.jmilne.org/math/Books/iAG2022.pdf . The new detector calculation and common-open argument are proved here; the fixed-point theorem alone does not supply them.

## 6. Core gates and the four relaxed-core repairs

The compressed nu3 construction with (9) proves the exact expected-core result for gamma1 at a>=9, gamma3 at a>=15, gamma5 at a>=21, gamma7 at a>=27, gamma9 at a>=33, and every odd gamma>=11 at a>=3gamma+2, retaining `a=gamma mod4`. For gamma>=11, at the base the sufficient core margin is

\[
(h-\gamma)^2-k-3(h-\gamma-1)
=(\gamma^2-10\gamma-3)/4\ge0.
\]

It increases under four-slice padding. The inherited nu1 scalar construction costs `3gamma` slices and, with the exact-core gate, works for gamma1 at a>=11, gamma3 at a>=13, gamma5 at a>=19, gamma7 at a>=25, and odd gamma>=9 at a>=3gamma, retaining `a=-gamma mod4`.

Exact equality with the expected core dimension is unnecessary for a zero-residual conclusion. If (8) and (10) give a nonempty open with `dim K<=Kbound`, the same detector/Borel proof gives full span once `gamma*q>=Kbound`. Four boundary cases improve the sharp starts:

| a | nu | gamma | p | b | k | Central pair distribution | Kbound | q | m |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
|17|3|5|12|4|14|four t2, two t3|975|195|399|
|21|1|7|14|3|7|seven t1|1841|263|536|
|23|3|7|16|5|19|five t2, three t3|2513|359|730|
|29|3|9|20|6|24|six t2, four t3|5181|576|1167|

The first three bounds are exact. For a29 only the displayed upper bound is used. All pair-product ranks are k on a simultaneous generic open. The scalar degree conditions hold in every row. At these starts the critical-count slacks are respectively 60,14,56,27, all strictly below their tangent denominators 813,1091,1481,2361.

When positive, `[Kbound-gamma*q]_+` is an upper bound for the unrestricted generic conormal. It must not be described as its exact value. This distinction matters precisely in these relaxed-core cases. Full details are in `core/DEFECTIVE_CORE_A17_SURPLUS5.md`.

## 7. Exact ceilings, both parities, and the quadratic bound

For (11), direct algebra gives

\[
4Z=C-\gamma(2a+\nu-4),\qquad
(aq+k)(a+2m-2)-am^2=\gamma q-Z.
\tag{16}
\]

The proposed point count is EXACTLY R_a(m), not merely an upper bound, iff

\[
\boxed{(\gamma-4)(a+2m-2)<C\le\gamma(a+2m-2).}
\tag{17}
\]

For each parity, the critical gamma decreases in steps of four. Every lower allowed gamma is available after the displayed leading one. For the relaxed leading cases, their Kbound threshold is checked separately before using (17); all subsequent lower gamma use the established expected-core theorem.

Except at a15, the largest relevant leading surplus is the largest odd delta<=a/3. Its opposite-parity companion is delta-2. The four relaxed-core rows repair the otherwise missing leading choices at a17,a21,a23,a29. At a15 the available leading surplus is three, with companion one.

The inherited width-one border says, for a=2s+1,

\[
r\ge s(m-\lfloor s/2\rfloor),\quad\operatorname{Spans}(a,m,r)
\ \Longrightarrow\ \operatorname{Spans}(a,m+1,r+s+1).
\tag{18}
\]

Starting in the leading delta family, this candidate at the next width has surplus delta+2. Its strict lower critical inequality is EXACTLY
`(delta-2)(a+2(m+1)-2)<C`. Thus it has the critical count until the opposite direct delta-2 family starts. At the switch, use that direct family, whose count is one lower; continuing to use the border count would be incorrect.

The capacity in (18) is automatic at the starts used here. Since delta<=a/3, (16) implies the starting q is greater than s^2 for a>=13. In nu1 the budget gap is `q+k-s*ceil(s/2)>0`; in nu3 it is `q+k-s*ceil(s/2)-s>0`. The relaxed-core starts only increase q. This covers both orientations of the parity bridge, including the index shift q to q+1 when nu3 leads.

Formula (3) is precisely the first width of the required parity with `delta(a+2L-2)>=C`. For the nonspecial a, delta>=(a-4)/3. Rounding to that parity costs less than two, hence

\[
L<\frac{3a(a-2)^2}{2(a-4)}-\frac{a-2}{2}+2.
\]

The difference between 2a^2 and this last expression is

\[
\frac{(a-1)(a-6)(a+4)}{2(a-4)}>0\quad(a\ge13).
\tag{19}
\]

The five numerical starts (4) also satisfy `L<2a^2`. Since delta=a/3+O(1), (5) follows. The exact interval endpoints, strict switches, exceptional starts and an independent arithmetic verifier are in `arithmetic/COMPRESSED_QUADRATIC_TAIL.md`.

For (5a), the same upper bound simplifies to

\[
L<\frac32a^2-\frac a2+9+\frac{24}{a-4}.
\]

Its excess over `3a^2/2` is negative for every a>=21: it is already negative at21 and strictly decreases. All relaxed starts with a>=21 also lie below `3a^2/2`. The two remaining values are `L(17)=399<433.5` and `L(19)=541<541.5`. This proves the stronger corollary, including both width parities.

## 8. Proof of the intermediate triple theorem

Split `B=(direct sum of s two-dimensional blocks) + C^e`. Put three own points in each two-dimensional block and assign them distinct marked C-coordinate columns. In block j choose a simple-spectrum operator T_j on A*=C^3. Take three eigenvectors x_{j,i} in A of its dual operator, with eigenvalues lambda_{j,i}, and take y_{j,i}=(-lambda_{j,i},1) in the two-dimensional block. The annihilator of their products is the graph

\[
L_j=\{(v,T_jv):v\in A^*\}.
\]

All unmarked C columns carry a full copy of this graph. The three own marked columns of block j vanish after its full tangent conditions. A column belonging to a different block has the form `(v,T_jv)` with
`v(x_i)=(T_jv)(x_i)=0`, hence carries a one-dimensional line. For each ordered pair of blocks, the three such foreign lines have independent first-coordinate projections on a nonempty open. In a diagonal T_j chart this is the standard quadratic map with coordinates proportional to `x2*x3,x1*x3,x1*x2`; three independent images and independent source vectors have an explicit witness. All finitely many opens coexist on the same irreducible eigenbasis parameter space.

One actual first-only evaluation, using the first B coordinate of block j and a C vector supported on a foreign triple, kills its three scalar lines. One evaluation kills each unmarked full graph column. Thus each pair block costs
`(s-1)+(c-3s)=c-2s-1` probes.

For each of the e singleton B coordinates, an unmarked C column is an arbitrary A* vector and takes one probe. The three marked columns of one group are the planes `x_i^perp`. Two probes with C coefficient rows `(1,1,1)` and three distinct coefficients give successive ranks three and three: a vector in their common kernel would be a common scalar multiple in all three planes, whose intersection is zero because the x_i form a basis. Thus each singleton costs `2s+(c-3s)=c-s` probes.

All these variable tiles have disjoint support. The full ordered probe list removes exactly three dimensions at every prefix, until it kills the conormal. Its length is

\[
E_0=s(c-2s-1)+e(c-s),\qquad
3E_0=3bc-3s(b+c+1).
\tag{20}
\]

The dimension-count lower bound on any conormal is `[3E0-3E]_+`, and the actual construction attains it for every E. This proves (6), including all prefixes. The proof uses actual product evaluations, not independent generic linear functionals. Full construction and audit are in `arithmetic/INTERMEDIATE_GRAPH_TRIPLE_THEOREM.md` and `core/INTERMEDIATE_TRIPLE_FAMILY_AUDIT.md`.

## 9. Global application, propagation, and a limitation

Suppose `r=ns`, `b>=2s`, `c>=max(b,3s)`, `n>=2`, and
`r(n+b+c-2)>=nbc`. Split the n-axis into pairs, with one triple if n is odd. Put 2s own points in every pair and 3s in the triple. All other points contribute their actual first arms. The exact pair formula and (6) give local conormals

\[
d[bc-s(n+b+c-2)]_+=0\quad(d=2,3).
\]

The finitely many local rank opens intersect in the same product of actual marked factors. Therefore the original full map spans at r.

For (7), split an m-axis, use `(m-3)/2` pairs and one triple, and set the other dimensions to a,m. Then

\[
a+2m-2=a(a-2),\qquad
\frac{am^2}{a+2m-2}=sm,
\]

and both local dimension bounds are exact equalities. This proves Corollary C. More generally, if `R_a(m)=sm` and `m>=a+1`, then `2s<=a` and `3s<=m`: either failure would put the integer ceiling at least one above its defining rational value. Thus the preceding allocation applies to every such critical-divisibility case.

The perfect family also propagates beyond its first width. Let m0,r0 be (7). Width two gives `Spans(a,m0+2j,r0+aj)`, with exact critical count as long as

\[
j(a-6)<a(a-2).
\tag{21}
\]

Width one followed by width two gives `Spans(a,m0+1+2j,r0+s+1+aj)`, critical as long as

\[
(a-4)j<a(s-1)+2.
\tag{22}
\]

Their exact slacks are respectively `j(a-2)` and `a(s+j)`. The width-one budget gap on a preceding source is `j+s*floor(s/2)>=0`.

These results do not make the pair/triple architecture universal. The separate obstruction in `triple/INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md` proves that for every odd a>=13 at m=a^2, the necessary point-allocation budget fails after either axis permutation, even if every local partial theorem attained its dimension bound. This is a limitation of that construction, not a defect of the original tensor variety.

Nor is a universal exception-free intermediate triple formula true. At `(b,c,t,E)=(3,4,4,1)`, the actual conormal is two whereas the naive count is one; at `(3,5,4,3)`, it is one whereas the naive count is zero. A skew-symmetric sector proves these lower bounds and explicit characteristic-zero witnesses attain them. The first failure also appears in the proof of Abo--Ottaviani--Peterson, Lemma 3.15, https://arxiv.org/pdf/math/0607191 . Theorem B avoids these cases by its exact stated range.

## 10. Return to fixed bounded factors and generic rank

Let N=am^2 and r=R_a(m). Full span at one complex tuple means some N-by-N minor of the ORIGINAL Jacobian is a nonzero polynomial in the actual x,y,z coordinates. Every Jacobian entry is quadratic, so its total degree is at most 2N. A nonzero polynomial of individual degree at most 2N cannot vanish at every point of the product grid `{0,...,2N}`: successively apply the univariate root bound in each variable.

Therefore there are fixed integer factor coordinates in `{0,...,2N}` at which the original tangent map is onto. These coordinates give exactly the `Fin(2N+1)` factors required by the assigned parent. Their choice is independent of T; only the linear preimage u,v,w depends on T. This transfers every square full-span conclusion above to the original bounded existential quantifiers.

Finally the rank-r polynomial parametrization has a surjective derivative and hence is dominant; its image contains a nonempty Zariski-open subset. The dimension bound for r-1 summands is `(r-1)(a+2m-2)<am^2`. Thus the complex generic tensor rank is exactly r. This does not assert that every tensor has tensor rank r: equation (1) is a tangent expansion with three arms per marked point.

The Jacobian/dominance framework and original generic-rank conjecture are in Friedland, *On the generic and typical ranks of 3-tensors*, §3 and Conjecture 5.1, https://arxiv.org/pdf/0805.3777 .

## 11. Evidence, literature scope, and remaining work

The complete mathematical statements, boundary conditions, and simultaneous parameter choices have been independently reviewed. The root verifier reconstructs the ORIGINAL radial and mixed-head equations in 18 exact finite-field cases, including mixed Ferrers ideals, all three axis ideals, padding, and the four relaxed-core boundary configurations. It retains both core-tail correction terms. A separate verifier builds actual central tangent columns and pair-product lists in five cases, including the dependent-first and defective-core regimes. Fixed scalar gadgets are checked exactly over the rationals. These are controls of the derivation; arbitrary dimensions follow from the symbolic proofs, not extrapolation from the examples.

The current primary-source check covers Friedland's original statement and listed exact families, Abo--Ottaviani--Peterson's partial-secant induction and relevant failures, Milne's fixed-point theorem, and the specifically identified Lickteig, Gesmundo and Blomenhofer--Casarotti comparisons. Previous and concurrent project results are pinned with source hashes. This is not an assertion that every publication or every archival construction has been exhausted. In particular no literature-priority claim is made for the displayed square formats.

The remaining task still includes infinitely many first dimensions and widths below L(a), beyond the already established earlier regions and the new sufficient families. The pair/triple budget obstruction explains one reason that a blanket local maximal-rank guess cannot close that gap. The full assigned parent and its geometric Lean formalization remain OPEN.
