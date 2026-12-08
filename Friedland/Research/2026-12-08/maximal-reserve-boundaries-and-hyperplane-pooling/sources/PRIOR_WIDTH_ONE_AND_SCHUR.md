# Odd square continuation: both parity tails and simultaneous actual core rows

2026-12-07 JST. Status: mathematical proofs and exact computational audits.
No new geometric Lean theorem or official submission is claimed.

## 1. Exact target and outcome

The assigned target remains
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Its original source blob is
`bc73a94c5ea4f7cc354ad490763be63b21276e26`.
The unaccepted proposed children of PR169348 are not substituted for it.

Put

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,\qquad N=am^2.
\]

`Spans(a,m,m,r)` means that there are fixed actual factors
`x_t in C^a`, `y_t,z_t in C^m`, for `1<=t<=r`, such that the linear map

\[
(u,v,w)\longmapsto\sum_{t=1}^r
\bigl(u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t
+x_t\otimes y_t\otimes w_t\bigr)
\tag{1}
\]

is surjective. In particular, the factors precede the arbitrary target
tensor in the quantifier order. The original parent requires their
coordinates in `Fin(2N+1)`, with the same surjectivity quantifiers.

**Main result of this continuation.** For every odd `a>=7` and every

\[
\boxed{m\ge M(a):=\frac{(a-2)(a(a-2)-1)}2,}
\tag{2}
\]

there is full span (1) at exactly `r=R_a(m)`, for both width parities.
The precise bounded integer witnesses and the expected complex generic
rank follow. The new ingredient is a literal width-one border theorem.
Its seed and width-two propagation are pinned earlier results, read and
audited here.

A concurrent construction also proves the exact generic corank for a
larger range of actual mixed-point counts. It gives a whole parity tail
with a quadratic onset for every odd `a>=17`. Combining it with the
width-one theorem gives a smaller explicit threshold for **both** parities when
`a=1 mod 4` and `a>=17`; for example, every `m>=630` is covered when
`a=17`. Section 6 states the exact conditions and the ceiling gate
needed for this combination. The universal both-parity conclusion (2)
remains in force for every odd `a>=7`.

The complete nine-dimensional family is also closed in this continuation:
`Spans(9,m,m,R_9(m))` holds for every `m>=9`, with the exact bounded
witnesses. Five additional finite seeds, their original local equations,
and all 512 same-factor cross-head commutators were verified. The full
seed argument is [nine_closure/PROOF.md](nine_closure/PROOF.md).

This is not a proof of every assigned odd square width. The range
`a<=m<M(a)` is still not uniformly closed for unbounded odd `a>=11`.
The previous even-square closure is preserved; it was not rerun in this
continuation. The case `a=5` is excluded by the assigned parent, and
`a=3` retains its earlier separate allowed even-width argument.

## 2. The width-one theorem and why the point count is exact

For odd `a=2s+1`, let `u=floor(s/2)` and `v=ceil(s/2)`.
The literal border consists of the entries with at least one new
long-factor coordinate when growing `(a,m,m)` to `(a,m+1,m+1)`.
It uses the two new-coordinate arms of old points and all three arms
of extra points; old first arms are not counted on the border.

The construction proves

\[
r\ge s(m-u)\quad\Longrightarrow\quad
\operatorname{Border}(a,m,1,r,s+1).
\tag{3}
\]

Here is the full reason. A border conormal has the unique expression
`y_0 p(x,z')+z_0 q(x,y')+y_0 z_0 c(x)`.
Use `s+1` extra first factors equal to the first `s+1` coordinate
vectors, with both new long coordinates one. Their long arms kill
`p,q,c` on these first slices. In every remaining slice, the first arms
at one zero-tail extra point kill `c`; tails on `u` distinct Z coordinate
units and `v` Y coordinate units kill those `p` and `q` entries.
There are `s` remaining first slices. Each has `m-u` remaining `p`
entries and at most that many `q` entries. Exactly `m-u` old coordinate
points on that slice kill them by their two new-coordinate arms.
Thus (3) uses actual factors and leaves no conormal coefficient.

A nonzero old-span minor and this nonzero border minor are polynomials
in the same old factors and the extra factors. Their opens intersect
on that irreducible parameter space. Generate the border first and
correct the old block with old tangent columns. Consequently

\[
\operatorname{Spans}(a,m,m,r)
\Longrightarrow\operatorname{Spans}(a,m+1,m+1,r+s+1)
\tag{4}
\]

under (3). This argument does not ask independently chosen old span and
border witnesses to have coincident factors.

For the tail, set

\[
d=a-2=2s-1,\quad g=(ad-1)/2=2s^2-1,\quad M=dg,\quad D_0=ad^2.
\]

The pinned odd-grid theorem gives `Spans(a,M,M,g^2)` with
`a+2M-2=D_0` and `aM^2=g^2D_0`. The prior universal width-two border
then gives, for every `j>=0`, the odd-width span at
`m=M+2j`, `r=g^2+aj`. Its slack is exactly `j`, less than
`D_0+4j`, so this count is `R_a(m)`.

The width-one budget at this point has positive surplus

\[
g^2+aj-s(M+2j-u)=g(s-1)+su+j>0.
\]

Equation (4) therefore gives the following even width with count
`g^2+aj+s+1`. Its slack is

\[
\frac{D_0+3}{2}+3j,
\]

strictly between zero and its denominator `D_0+4j+2`. Hence that count
is also exactly the ceiling. This proves (2) for both parities.

The complete proof is
`geometry/WIDTH_ONE_BORDER_AND_BOTH_ODD_TAILS.md`;
the independent source and map audit is
`literature/WIDTH_ONE_AND_ODD_TAIL_AUDIT.md`.

## 3. Audited seed dependencies and bounded witnesses

The odd-grid source blob is
`903041c9b891409b5763a54354e3908e60b0d61e`.
Its actual pair-pair base is a 12-by-12 integer matrix with determinant
`+1`, independently reconstructed here. The arbitrary-dimensional
steps are disjoint long-coordinate block sums, an explicit singleton
cross sector with exactly one missing row per long coordinate, and a
common product of nonzero determinant polynomials. The two-coordinate
center base makes the two arm lists agree at their common grid point.
The cell-supported variables match the original `Grid.LocalSpan` and
`Grid.spans_of_cell`, whose ancestor source blob is
`673c04b5d83642f872bcde896424ac50edd7ae1e`.

The width-two source blob is
`8a13ad2749218954d25d2368d71983664490c57e`.
Its odd interpolation and its five-slice fixed gadget are retained.
The latter's 16-by-15 matrix was independently reconstructed here;
deleting row zero has determinant 15 modulo 101.

For any full span, a maximal minor of the original polynomial Jacobian
is nonzero and has total degree at most `2N`. A nonzero polynomial of
degree at most `2N` in each variable cannot vanish everywhere on
`{0,...,2N}` in each variable: induction on the number of variables
reduces this to the univariate root bound. Thus the required fixed
`Fin(2N+1)` factors exist. This is the original bounded predicate, not
only an unbounded generic-rank statement. The dimension bound on the
sum parametrization gives the matching generic-rank lower bound.

## 4. A uniform extension of the actual odd core reduction

The second result works at every ordered odd format arithmetically.
Write `a=2t+3`, and choose

\[
h=\begin{cases}t+1&m\equiv t+1\pmod2,\\t+2&m\equiv t\pmod2,
\end{cases}
\quad q=(m-h)/2,\quad \nu=2h-a+2\in\{1,3\}.
\]

For the expected count, let `k=R_a(m)-aq`. Then

\[
k=\left\lceil\frac{a\nu}{4}
+\frac{a(a-2)^2}{4(2m+a-2)}\right\rceil,
\qquad 1\le k<h^2.
\tag{5}
\]

Take `a` pure points in each head block of width two and `k` common
core marks. The first bases may respect the old `3+2+...+2` decomposition,
or be arbitrary bases in the enlarged parameter family. The pure
tangents and only the first arms of the marks have exact generic
conormal dimension

\[
\delta_{\rm partial}=a(h^2-k)+a\nu q.
\tag{6}
\]

All marked-admissible core values lift, and there are `a nu` free strip
variables per head block. The explicit small-core width-two border
proves that the actual `4k` mixed head rows have rank `a nu` on these
free variables, simultaneously in all blocks with the same core marks.
Eliminating them leaves

\[
\gamma=4k-a\nu
\]

actual Schur rows per block. This is a proved rank statement, not a
counting assumption. `EXTENDED_PARTIAL_THEOREM.md` also proves (6) for
all `h>=t+1` and `0<=k<=h^2` in the fixed-summand family.

When `k<a` and `h^2-k>=2h-2`, the core long arms have exact dimension
`2k(h-1)` because the marked first vectors are independent. Hence all
remaining head rows act on the same space `K` of dimension

\[
Z=a(h^2-k)-2k(h-1),\qquad q\gamma-Z=\sigma,
\quad\sigma=R_a(m)(a+2m-2)-am^2.
\tag{7}
\]

The full original conormal is exactly the common kernel of those actual
maps on `K`. The conditions above hold throughout the regime `k<a`
where the old `h<=t` construction has no admissible core.
The joint rank of these actual Schur maps requires a further argument.
Sections 5 and 6 establish specified regimes; equation (7) alone does
not prove the unrestricted joint-rank statement.

## 5. The actual Schur-family spanning step is proved for nu=1

For `a=2h+1>=9` and `k=ceil(a/4)<h`, the actual one-block Schur row
spaces span all of `K*` as the block's actual pure factors vary while
the marks remain fixed. This is proved in
`geometry/NU1_SCHUR_FAMILY_SPAN.md`.
Its full independent review is `literature/NU1_SCHUR_FAMILY_AUDIT.md`.

Independent marked lists can be sent to coordinate triples. Then `K`
is a coordinate subspace. The intersection of all block kernels is
invariant under the full diagonal torus and under shears preserving
the marks. If this common kernel were nonzero, it would contain a
fully unmarked rank-one coordinate tensor. It therefore suffices to
detect one such tensor with an actual block.

The proof constructs this detector with the odd-border monomial tails.
A group of three pure slices has head nodes `1,2,3`. A specific core
tensor with first coefficients `(1,-1,0)` is kept in all marked core
annihilators. The exact divided-difference solve gives

\[
q_i(*)=t_i^{-3}p_i(*)+\alpha_i t_i^h.
\]

The actual left-null head combination
`(-60/11,1,-36/11,85/11)` evaluates on that tensor as

\[
\boxed{\frac{49-304\,2^h}{11}\ne0.}
\tag{8}
\]

The degree bound used in this computation is `h+3<=2h-1`, hence
`h>=4`. A perturbation within the three annihilating hyperplanes keeps
the detector tensor fixed and makes the mark lists independent. The
torus/shear argument now proves spanning with the actual shared marks.

For `gamma=1`, independent blocks therefore have exact stack rank
`min(q,Z)`, and the full conormal has dimension `[Z-q]_+`. For
`gamma=3`, this family-spanning argument proves rank at least `min(q,Z)`
and full span when `q>=Z`; family spanning alone does not prove the
optimal three-row rate. The concurrent theorem in Section 6 supplies
that optimal rate under its additional hypotheses, using independent
private parameter sets. The width-one theorem in Section 2 supplies
the uniform opposite-parity tail.

A separate general torus stacking lemma proves the optimal rate when
an additive ordering of the coordinate columns has nonzero consecutive
`gamma`-column minors. Its actual `a=9,h=4,k=3` hypotheses were checked
completely, including independent literal reconstruction. No
arbitrary-dimensional minor theorem is inferred from that example.

## 6. Simultaneous surplus rows and a quadratic onset in one parity

The concurrent proof and its independent geometric audit are
[concurrent/PROOF.md](concurrent/PROOF.md) and
[concurrent/AUDIT.md](concurrent/AUDIT.md). They prove the following
exact statement for the original three-arm tangent map. Let

\[
a=2h+1,\quad h\ge2,\quad q\ge1,\quad
1\le k\le h,\quad \tau=4k-a\ge1,\quad 10k\le3a-1,
\]

\[
m=h+2q,\qquad r=aq+k,\qquad D=ah^2-k(2a-3).
\]

Then its generic conormal dimension is exactly

\[
\boxed{\delta=[D-\tau q]_+.}
\]

Here `[x]_+=max(0,x)`. The construction uses the same `k` marked core
points in all blocks. It is stronger than the union-of-row-spaces
spanning statement in Section 5.

### Why the surplus rows can be chosen simultaneously

Write `w=k-tau` and `b=(tau+1)/2`. There are `tau` active triples and
`w` passive quadruples, using all first coordinates because
`3tau+4w=a`. The condition `10k<=3a-1` is exactly `b<=w`, which allows
the required lending of tail columns. Every active triple receives its
own two U-tail columns and two V-tail columns. Different active triples
use disjoint free columns. The marked first vectors are the group sums;
the marked long vectors are prescribed sums within these private sets.

The exact local determinants are `104`, `187/42`, and `162`. After
eliminating the triple's three free modes, the first two detect a
nonzero corner of its actual core row modulo its own marked lines.
The transformations fixing those two marked vectors act only on that
triple's private columns. They preserve every marked-vector equality and leave the
other active rows unchanged. The orbit of a nonzero corner spans the
whole two-factor core. Opposite variations of two first vectors in
the same group preserve their marked sum and make this row detect
any nonzero residual core tensor.

Consequently each active row family separates every nonzero tensor in
any residual subspace, and the families have disjoint free parameters.
Their rows can be chosen independently in succession. Invertibility
of the first and tail bases is restored by intersecting nonzero
determinant opens on the full constrained affine parameter space.
This proves `min(tau,dim S)` independent rows per block on any remaining
core `S`, and `min(tau*q,D)` rows after `q` blocks. The cross-head
commutator opens coexist on the unrestricted actual-factor space.
The opposite bound follows from the exact parameter identity

\[
am^2-r(a+2m-2)=D-\tau q.
\]

### Exact expected ranks and the parity tail

The corank theorem allows `r` below or above the critical count. A
full-span instance has exactly `r=R_a(m)` when

\[
0\le \tau q-D<4q+2a-3.
\]

For the uniform critical-rank consequence, let any odd `a>=17` be given
and put

\[
h=(a-1)/2,\qquad K=\left\lfloor\frac{3a-1}{10}\right\rfloor,
\qquad \tau_K=4K-a,\qquad D_K=ah^2-K(2a-3),
\]

\[
Q=\left\lceil\frac{D_K}{\tau_K}\right\rceil.
\]

In this range `ceil(a/4)<=K<=h` and `tau_K>=1`. At every `q>=Q`, use
the actual expected residual

\[
k_*(q)=R_a(h+2q)-aq
=\left\lceil\frac{a(h^2+q)}{4q+2a-3}\right\rceil.
\]

Indeed,

\[
k_*(q)\le K\quad\Longleftrightarrow\quad \tau_Kq\ge D_K.
\]

Also `k_*(q)>=ceil(a/4)` since `4h^2>2a-3`. Thus `k_*(q)` satisfies
all hypotheses of the corank theorem. Its ceiling definition gives
full span at exactly `aq+k_*(q)=R_a(h+2q)`. The residual is allowed to
vary with `q` between `ceil(a/4)` and `K`; the fixed value `K` supplies
the onset bound and need not itself be the critical residual at every
later width.

It follows that every width `m=h+2q` with `q>=Q` is covered at expected
rank. This is the parity `m congruent to h modulo 2`. For `a>=45`,
`tau_K>=a/10`, so `Q<=10h^2`: the onset is quadratic in `a`.
The finitely many smaller first dimensions `17,...,43` use the same
explicit formula for `Q`.

For example, `a=17` gives `h=8`, `K=5`, `tau_K=3`, `D_K=933`,
`Q=311`. Hence every even `m>=630` is covered, and at the first width
the rank is `R_17(630)=5292`. This conclusion follows from the general
construction; no dense `17 x 630 x 630` Jacobian was computed.
The both-parity tail (2) continues to cover every `m>=1905` for this
first dimension; the next corollary improves that both-parity threshold
to 630 by an exact additional argument.

### Combining with width-one growth: both parities when a=1 mod 4

The independent arithmetic audit is
[arithmetic/WIDTH_ONE_TRANSFER_OF_CONCURRENT.md](arithmetic/WIDTH_ONE_TRANSFER_OF_CONCURRENT.md).
For a concurrent full-span instance at the expected count, write
`sigma=tau*q-D`. The width-one point budget is available, but obtaining
the expected count at the next width also requires the exact ceiling
gate

\[
\sigma\le2q+3h-2k.
\]

This extra gate is needed because the width-one construction adds
`h+1` points. A general quadratic both-parity conclusion for all odd
first dimensions does not follow from the concurrent theorem.

For `a=1 mod 4`, `a>=17`, take the fixed minimal residual

\[
h=(a-1)/2\text{ even},\qquad k_0=(a+3)/4,\qquad \tau_0=3,
\qquad D_0'=ah^2-k_0(2a-3).
\]

These parameters satisfy the concurrent theorem. Thus every even width
`h+2q` with `q>=q0:=ceil(D0'/3)` has full span at the expected count.
The width-one ceiling gate becomes

\[
q\le D_0'+3h-2k_0.
\]

It therefore covers the following odd widths through that endpoint.
The old odd-grid parity tail starts at `M(a)`, and its index in these
odd widths is exactly

\[
\frac{M(a)-h-1}{2}=D_0'+3h-2k_0+1.
\]

There is no missing odd width between the bridge and the grid tail.
Consequently both parities are covered for every

\[
\boxed{m\ge B(a):=h+2\left\lceil
\frac{ah^2-\frac{a+3}{4}(2a-3)}{3}\right\rceil,
\quad a\equiv1\pmod4,\ a\ge17.}
\]

In particular, `B(17)=630`, improving the universal threshold
`M(17)=1905` for both parities. This uses the minimal residual `k0`,
which can have a later onset than the larger-`K` one-parity theorem.
The improved both-parity threshold `B(a)` is still cubic: its leading
term is `a^3/6`, compared with `a^3/2` for `M(a)`. The quadratic bound
belongs to the `K`-based one-parity theorem.

Two smaller first dimensions have separate established inputs. For
`a=9`, the saved torus-stack witness at width 70, followed by stable
width-two propagation, provides all even widths from 70. The same
ceiling gate bridges the odd widths to the old grid tail at 217, so
all `m>=70` are covered. The additional finite seeds below close every
remaining width for `a=9`. For `a=11`, the saved actual `nu=3` Schur
stack gives the final even seed `m=144,r=768`. Width-two propagation
gives every even width from 144; width-one growth gives odd widths
145 through 439 at the exact ceiling, and the odd grid begins at 441.
Thus both parities are covered for every `m>=144` when `a=11`.
For `a=13`, the family-span theorem of Section
5 gives the safe onset `q>=D=376`, hence all even widths from 758.
Width-one growth bridges the odd widths through 779 and the old grid
tail starts at 781, proving all `m>=758`. The smaller candidate onset
`q=ceil(376/3)=126` is not established for `a=13` by these results.

For `a=3 mod 4`, the concurrent ceiling gate can fail on later
intervals before the grid tail. The one-parity quadratic theorem and
the universal both-parity threshold `M(a)` remain valid, while a
uniform quadratic both-parity threshold is not established by these
arguments in either residue class.

## 7. Auxiliary first-arm theorem and ruled-out shortcuts

For vector dimensions `(c,m,m)`, let `T_c(m;v,u)` denote the partial
statement with `v` full tangents and `u` independent first-factor arms.
The proof in `literature/AUXILIARY_ARM_LEMMA.md` gives, for every
`c>=2` and integers `q,u>=0`,

\[
q(c+2m-2)+u\ge m^2\quad\Longrightarrow\quad
T_c(m;cq,u)\text{ fills the ambient space}.
\tag{9}
\]

For the three-dimensional summand, the curvature equation supplies the
one missing interpolation equation, so only `2h-1` external first-arm
points per head block are needed. Combining the two- and three-dimensional
summands gives (9). In particular, every ordered square format with
`a` dividing `R_a(m)` is covered. This is a residue criterion for all
parameters, not merely the two previously displayed families.

The Abo–Ottaviani–Peterson superabundance theorem requires both partial
children to be true and superabundant. Ordinary even-square closure
alone does not supply a child with fewer full tangents and additional
first arms. At a perfect count, a proper first-axis split of dimension
`b` requires `a` to divide `b R_a(m)`. If `gcd(a,R_a(m))=1`, every
proper first-axis split of this kind is blocked. The odd perfect grid
seeds above have exactly that coprimality. This is a restriction of that
method, not a tensor-rank obstruction.

The separate pure split into an even subspace and a line also fails
uniformly for ordered `m>=18`: its exact line-conormal requirement and
its intrinsic `ell(ell-1)` tangent loss are incompatible with the
critical slack. Deformations and projections are not excluded by that
calculation. An even-to-odd projection gives a conditional contraction
problem for `m>=a+1`; small conormal dimension alone does not establish
the required contraction injectivity. These limits are proved and
scoped in `arithmetic/ODD_CORE_ARITHMETIC.md`.

### The complete nine-dimensional family

The exact width-two seed list is

\[
\{9,10,11,12,15,18,21,28,41,70,217\},
\]

with expected ranks `30,34,38,42,55,68,81,112,170,300,961`.
At every other width `m>=11`, `R_9(m)=R_9(m-2)+9`; there are no later
seeds because both parity corrections have reached their permanent
ceilings by 217. The prior universal width-two border therefore
reduces all widths to precisely this finite list.

Widths 9, 10 and 11 have saved original full Jacobians; width 21 follows
from the proved auxiliary-arm lemma because its rank 81 is divisible
by 9. Widths 70 and 217 have the actual Schur/torus and odd-grid
certificates. The five remaining widths are now certified as follows.

| Width | Critical point count | Actual core-kernel dimension and stack rank | Head blocks |
|---:|---:|---:|---:|
| 12 | 42 | 54 | 4 |
| 15 | 55 | 55 | 5 |
| 18 | 68 | 69 | 7 |
| 28 | 112 | 84 | 12 |
| 41 | 170 | 89 | 18 |

All 46 local border systems have full rank over `GF(1009)`. Their
shared core kernel is computed from the original marked equations,
not inferred from a generic dimension formula. In particular, width
15 has ten marks in first dimension nine and does not use an
independence assumption for those ten first vectors. All 512 ordered
cross-head commutators for these SAME exported factors are invertible
at the same prime. Thus the exact block elimination proves full rank
of each original global tangent map for the saved factors. The width
15 instance was additionally checked by the independent full original
Jacobian implementation: 2025 rows, rank 2025. No dense global matrix
is claimed for the other four newly added seeds.

The resulting integer factors lie in `0,...,1008`, within each seed's
required bound. General-width gluing uses the nonzero-minor grid bound
from Section 3. This proves the entire `a=9` subfamily as a
computer-assisted mathematical theorem. It is not a new Lean proof.
The complete derivation, factor files, replay and cross-head data are
in [nine_closure/PROOF.md](nine_closure/PROOF.md).

## 8. Executed verification and its limits

| Check | Executed scope | Result |
|---|---|---|
| Full original odd Jacobians, old cores | 9 configurations at each of 1009 and 1013 | All 18 full; identical-factor partial ranks verified with independently oriented elimination |
| Extended-core staged original Jacobians | 8 configurations at each of 1009 and 1013 | All 16 full; partial, core and homogeneous strip stages match |
| Actual Schur stacks with shared marks | `(a,nu)=(7,1),(9,1),(9,3),(11,3)` | Ranks 41,99,106,207 at widths 85,70,217,144; no full dense global Jacobian claimed for these stacks |
| Width-one projected original Jacobians | 5 configurations, two primes; 2 removed-point controls | All 10 positive ranks full; controls lose exactly two |
| Uniform detector formula | Exact rational solves for `h=4,...,9` | All six values match (8); arbitrary `h` follows from the written identity |
| Concurrent private-group gadgets | Independent original local equations over the rationals | Anchor and nonanchor ranks `33 -> 36 -> 37` after the mixed head rows and the appended core detector; quadruple ranks `44 -> 48` |
| Auxiliary three-dimensional partial tangents | 14 configurations, two primes | All 28 literal ranks match |
| Odd core arithmetic | 54,684 widths, odd `a=5,...,31`, through exact tails | All identities, core lattices and boundary assertions pass |
| AOP budget and sufficient menu arithmetic | 351,134 formats, odd `a=5,...,101`, `a<=m<=2a^2` | All exact assertions pass; numerical admissibility is distinguished from geometric coverage |
| Fixed proof gadgets | 12-by-12 integer pair-three; 16-by-15 five-slice border | Determinants `+1` and `15 mod 101` respectively |
| Five missing `a=9` seeds | Widths 12,15,18,28,41, all at 1009 | All 46 local systems, full core stacks and 512 same-factor cross heads pass; width 15 additionally has direct full Jacobian rank 2025 |

Saved factors, matrices, seeds and hashes make the finite computations
reviewable. Generic family claims rely on the written polynomial and
row-elimination proofs. Full-span checks do not prove all smaller ranks
nondefective. Failed specializations, when used as explicit controls,
are not claimed to be generic defects.

No new geometric Lean theorem is established by this bundle. The earlier
successful CI run applies only to its imported auxiliary arithmetic and
induction declarations. The concurrent arithmetic candidate's recorded
[CI run 47820556831, job 146633659035](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47820556831/job/146633659035)
at commit `119980f8765357ce8637aa2742f77c5cc31776e4` was **cancelled**
during the build/kernel/axiom step; its verified-commit step was skipped.
It supplies no completed verification result. Neither record certifies
the new geometry. The assigned parent, its remaining odd middle ranges,
and the geometric formalization remain open.

## 9. Primary references and exact local source map

- S. Friedland, *On the generic and typical ranks of 3-tensors*,
  arXiv:0805.3777v5, Section 5:
  <https://arxiv.org/pdf/0805.3777>.
- H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of
  Segre varieties*, arXiv:math/0607191v3, Definition 3.2 and
  Theorems 3.4–3.5:
  <https://arxiv.org/pdf/math/0607191>.
- Exact parent, original map/grid definitions, prior odd partial rank,
  width-two border and odd-grid proof are included with their Git blob
  identities in the bundle source manifest. The new source-minor audits
  are contained in the mathematical notes above.

The literature review was targeted to definitions, valid induction
hypotheses and the known odd three-dimensional exception. No exhaustive
classification or new-to-literature priority is asserted.
