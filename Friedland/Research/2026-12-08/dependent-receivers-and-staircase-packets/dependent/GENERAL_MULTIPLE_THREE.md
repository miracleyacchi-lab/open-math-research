# Actual interpolation for three-slice receivers with a multiple of three marks

2026-12-08. The root researcher and `/root/uniform_proof` independently
arrived at the following two-/three-column assembly while extending
the explicit relation-kernel construction. The dimension conclusions
overlap established Abo–Ottaviani–Peterson induction consequences;
this file supplies an explicit actual-factor construction and interface,
not a claim of a new-to-literature rank theorem. The original general
square conjecture remains open.

## 1. Statement

For `n≥1`, let `t=3n`, and let `b,c≥2n`. Let `f_3(b,c,t,E)` denote
the generic conormal dimension of `t` full actual tangents and `E`
actual first-only arms in `A⊗B⊗C`, with dimensions `(3,b,c)`.
Then, for every integer `E≥0`,

\[
\boxed{f_3(b,c,3n,E)
=[3bc-3n(b+c+1)-3E]_+.}\tag{1}
\]

All first-only arms are evaluations at actual pairs `(y_e,z_e)`.
The construction uses a single shared tuple of the `t` marked pairs
`(x_i,y_i)` across every third-factor block.

## 2. Two local packet lemmas

Assume first that `b≥2n+1`, and set

\[
H=b-2n-1\ge0,\qquad h=2b-3n-1=n+1+2H.
\tag{2}
\]

Each packet has **three full marks**, the other `3n−3` marked pairs
contributing their third-only arms. The packet third factors of the
three full marks are fixed as specified below. The other marked pairs
are unrestricted actual pairs in `A⊗B`.

**Two-dimensional packet.** In `dim C=2`, take its three full-mark
third vectors to be `(1,0),(0,1),(1,1)`. Its generic conormal dimension
before first-only probes is `3H`, and `H` actual first-only probes
saturate it.

**Three-dimensional packet.** In `dim C=3`, take the three full-mark
third vectors to be a basis. Its generic conormal dimension before
first-only probes is `3h`, and `h` actual first-only probes saturate it.

Both statements hold on nonempty opens of the same unrestricted marked
pair space (with the respective choice of the three distinguished
labels). Their saturation witnesses also give the optimal rank of
every prefix of probes.

### Proof by actual B blocks

Split

\[
B=B_0\oplus B_1\oplus\cdots\oplus B_{n-1}
\oplus\bigoplus_{j=1}^{H}\mathbf C u_j,
\quad\dim B_0=3,\quad\dim B_l=2\ (l\ge1).
\tag{3}
\]

The three full marks have first factors `e_1,e_2,e_3` and second
factors the basis of `B_0`. Allocate three of the `3n−3` third-only
marked pairs to each `B_l`. Their second factors are supported there.
No marked second factor is supported on the last `H` lines.

For a two-dimensional packet, the three own second-arm conditions
force every `A×C` matrix at a fixed `B` coordinate to have the form

\[
M=\begin{pmatrix}0&a\\b&0\\c&-c\end{pmatrix}.\tag{4}
\]

At each of the three marked `B_0` coordinates, the corresponding
first and third own arms set all three variables to zero. Thus the
base `3×3×2` block has zero conormal without external probes.

On a two-dimensional `B_l` with basis `(f,g)`, take its three
third-only pairs to be

\[
((1,2,3),f),\quad((2,3,1),g),\quad((1,1,1),f+g).
\tag{5}
\]

The first two pairs impose two equations on their respective columns
of type (4), leaving one scalar in each. For a first vector
`x=(x_1,x_2,x_3)` that scalar parametrization is

\[
M(x,d)=
\begin{pmatrix}0&d/x_1\\-d/x_2&0\\d/x_3&-d/x_3\end{pmatrix}.
\tag{6}
\]

The last pair in (5) imposes two equations on the remaining scalars,
with coefficient matrix

\[
\begin{pmatrix}-1/6&2/3\\2/3&-1/2\end{pmatrix},
\qquad\det=-13/36\ne0.\tag{7}
\]

So every `B_l×C` growth block vanishes. On each remaining line
`C u_j`, (4) still describes three variables. One actual first-only
probe at `(u_j,(1,2))` returns `(2a,b,-c)` and kills them. Exactly
`H` first-only probes suffice for the complete two-dimensional packet.

For a three-dimensional packet, the own second arms force zero
diagonal in the `A×C` matrix at every `B` coordinate. On `B_0`, the
three full marks leave six off-diagonal scalar variables. Two probes
with `B` vector `(1,1,1)` and respective `C` vectors `(1,1,1)` and
`(1,2,3)` kill them, as in `PROOF.md`, Lemma 2.

On each two-dimensional `B_l`, use the explicit cyclic construction
from that lemma: with

\[
T=\begin{pmatrix}0&1&0\\0&0&1\\1&0&0\end{pmatrix},
\quad x_\mu=(1,\mu^2,\mu),\quad y_\mu=\mu f+g
\quad(\mu^3=1),
\]

the three actual third-only pairs force `M_1=−TM_0`. One first-only
probe at `(f,(1,1,1))`, together with the two zero diagonals, forces
`M_0=M_1=0`. This costs one probe per `B_l`.

Each remaining line `C u_j` carries a zero-diagonal 3×3 matrix.
Two first-only probes at that line, with `C` vectors `(1,1,1)` and
`(1,2,3)`, kill the two off-diagonal entries of every row: the relevant
two coefficients are distinct. Thus its cost is two probes. The total
three-dimensional-packet cost is

\[
2+(n-1)+2H=h.\tag{8}
\]

All these are supported actual arms and all own second-arm directions
used in the growth blocks belong to the same three full marked points.
The witnesses therefore give nonzero maximal minors of the literal
packet maps. Their dimension-count lower bounds before the probes are

\[
\begin{aligned}
6b-3(b+3)-2(3n-3)&=3H,\\
9b-3(b+4)-3(3n-3)&=3h.
\end{aligned}\tag{9}
\]

Since respectively `H` and `h` arms, each of rank at most three,
remove everything, those lower bounds are attained and every probe
prefix is optimal. Nonzero minors give the asserted generic opens.
This proves both packet lemmas.

## 3. Dependent third columns: 2n≤c≤3n

Put

\[
a_2=3n-c,\qquad a_3=c-2n.
\]

Both are nonnegative, and `a_2+a_3=n`. Split the third factor into
`a_2` blocks of dimension two and `a_3` blocks of dimension three.
Assign three different marked labels to each block. This uses all
`t=3n` labels and has total third width
`2a_2+3a_3=c`. On a two-dimensional block use the marked third
vectors `(1,0),(0,1),(1,1)`; on a three-dimensional block use its
basis. The resulting `Z:C^(3n)→C^c` has full rank and exactly
`3n−c` independent three-label relations.

Consider a conormal supported on one such third block. Its three
assigned labels impose their full tangent conditions. All other marked
labels have third vectors in disjoint blocks, so their first and
second arms vanish on this component, but their third arms impose
the actual `3n−3` pair equations. Thus the local system is exactly
one of Section 2's packet systems. There is no independent-column
assumption within a two-dimensional packet.

Give every two-dimensional packet `H` first-only probes and every
three-dimensional packet `h` probes, supported in its own third block.
For each packet its nonzero minor is a nonzero polynomial in the
**same unrestricted list of all `3n` actual marked pairs**, together
with its private probe variables. Each such local parameter projection
is surjective. The finitely many nonempty opens therefore intersect
in their common irreducible global parameter space. At that common
point every packet is saturated, hence the original conormal is zero.

The total probe count is

\[
\begin{aligned}
E_0&=(3n-c)(b-2n-1)+(c-2n)(2b-3n-1)\\
&=bc-n(b+c+1).\tag{10}
\end{aligned}
\]

It is nonnegative in the present range. The lower bound for the own
conormal is `3E_0`, and the `E_0` probes remove at most `3E_0`.
Their full-rank witness makes that bound exact. Consequently every
prefix has rank `3E` until saturation; extra probes can be padded.
This proves (1) for this entire dependent interval.

## 4. Width c≥3n, including its actual free-column interface

Take `n` three-dimensional marked blocks, with three own labels in
each, and `c−3n` free third coordinates. The marked blocks cost `n h`
probes by Section 2, again on a common actual-pair open.

Each free third column carries

\[
L=P^\perp,\qquad \dim L=3b-3n=3(b-n).
\]

Choose a subspace `Y⊂B` of dimension `b−n`. The `3n` actual pair
products generically project to a basis of
`A⊗(B/Y)`, of dimension `3n`; coordinate rank-one products exhibit
the required nonzero determinant. Hence `(P+A⊗Y)^perp=0`.
Evaluations at a basis of `Y` kill the free column using `b−n`
actual first-only probes. This projected-rank open meets all the
packet opens in the same pair space.

The complete probe count is

\[
nh+(c-3n)(b-n)=bc-n(b+c+1)=E_0.\tag{11}
\]

As before, the full witness and the dimension lower bound establish
the optimal own dimension and every probe prefix, proving (1).

## 5. The boundary b=2n

If `b=2n` and `c≥2n+1`, interchange the two long factors and apply
the preceding construction with first long width `c`. Both the full
tangents and the first-only arms are symmetric in these two factors.

It remains to consider `b=c=2n`. Section 3 at `(b,c)=(2n+1,2n)`
has `H=0`, only two-dimensional packets, and `E_0=0`. Thus its `3n`
own full tangents span without external arms. Project the first long
factor onto a `2n`-dimensional quotient. The image of every tangent
is the tangent at the projected factors, so the same `3n` points still
span the smaller target. A nonzero maximal minor permits a generic
nonzero-factor perturbation if necessary. Its corank is zero, matching
the positive part in (1), whose untruncated value at `E=0` is `−3n`.

This completes every case of the theorem.

## 6. What this supplies for the square parent

The new construction proves the required partial-tangent formula even
when **both** long marked lists are dependent. It supplies a concrete
local input for a pair/triple first-factor decomposition. Precisely,
let `a,m` be integers with `3≤a≤m`, and put

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

Assume `r=an` for an integer `n≥1`. Then `2n≤m`: since `a≥3`,

\[
r<am/2+1\quad\Longrightarrow\quad a(2n-m)<2.
\]

The integer `2n−m` therefore cannot be positive. Assign `2n` own
points to each two-slice block and `3n` to each three-slice block.
The retained exact pair theorem and (1) make each local signed corank
`d[m^2−n(a+2m−2)]`, which is nonpositive at the critical budget.
Their actual common-factor nonempty opens give the original witness.
This is a rigorous sufficient **divisible-count** application. It is
not a proof for critical `r` that is not divisible by `a`, and it is
not asserted to be new relative to established induction results.

The congruence remainder in allocating local own counts is a remaining
global issue. The theorem does not replace it by dimension feasibility
or by arbitrary scalar rows.

## 7. Provenance and attribution

The literal relation-space formulation and the three-normal structural
theorem are in the frozen main `PROOF.md`, SHA256
`1cc899ed7bbe1113495752bbd4b002c856eec0aa8eed1ee3d060b4799e128806`.
Its independently reviewed mixed-arm Lemma 2 supplies the cyclic
block used above; the two-dimensional block is written explicitly in
(4)–(7). No new rank search or finite-example extrapolation is used.

The independently recorded small actual cross-arm certificates in
`../cross_tile_controls/PROOF.md`, SHA256
`d65f63de58e9526240e46ff3211b70b28fb1ae91422149e24fc70e0ffc6f6007`,
§§2–3 give alternative witnesses for the `2×3` and `2×2` growth
blocks (transpose the long factors in §2). Their literal square
determinants are respectively `−4` and `−1`. Those certificates are
not needed to infer an unbounded formula from examples: the uniform
assembly and its shared-pair open intersection were proved in
Sections 2–5 above. They identify the same exact small bases, with
integer actual factors, independently of the cyclic witness.

The existing `compressed-surplus-and-intermediate-triples/PROOF.md`,
§8, already establishes the relevant independent-third-column range.
The independent primary-source comparison identifies the main odd
receiver dimension assertion with consequences of Abo–Ottaviani–
Peterson, *Induction for secant varieties of Segre varieties*,
arXiv:math/0607191, Theorems 3.4–3.5 and Proposition 3.17. The small
packet bases here are compatible with that classical induction.
The precise source comparison and reduction tree are recorded in
`../latest_packet_audit/AOP_PARTIAL_SECANT_COROLLARY.md`, SHA256
`e6c8cacefef51f69abbd6c9467268ad65386ebf851ea3fff1bc5e6a15fbdda90`.
This explicit construction and shared-factor interface are recorded
without a literature-priority claim. Neither an original conjecture
resolution nor a geometric Lean formalization is asserted.
