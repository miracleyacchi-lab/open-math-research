# Uniform three-support completion by a two-column growth tile and bounded clusters

2026-12-08. Baseline `19453925`; the latest ledger tail was read.
This is a general actual-factor construction with three fixed exact
finite bases. It completes the three-column core after replacing a
single long support cycle by disjoint cycles of sizes 3, 4, and 5.
It does **not** assert nonvanishing for the originally fixed single
cycle at every size, nor closure of the full Friedland conjecture.

The dependencies are the actual ordinary-cell reduction in
[TRIPLE_SUPPORT_ATTEMPT.md](../../actual-two-block-completion/local-construction/TRIPLE_SUPPORT_ATTEMPT.md),
the retained exact local pair conormal formula, and the three base
certificates described explicitly below. The growth proof itself is
symbolic and uniform.

## 1. General supported core and its growth operation

Let `A=direct-sum_(i=1)^g U_i`, with `dim U_i=2`, and let
`dim B=B_0`, `dim D=3`. Consider the following actual arms:

- `g` full pure points, one with first factor in each `U_i`;
- `g` full mixed points, with prescribed allowed supports among
  the `U_i` that contain a perfect matching between the mixed
  labels and the groups;
- `q` C-only pairs in each group, each contributing
  `x tensor y tensor D`, with `x in U_i`;
- `E` additional first-arm-only pairs, each contributing
  `A tensor y tensor z`.

All three arms of every full point use its same factors. The
first-arm-only pairs are single actual labels, not independently
chosen pairs for separate first-plane groups.

**Growth theorem.** If this supported system generically spans
`A tensor B tensor D`, then the system with

\[
\boxed{B_0\longmapsto B_0+2,\qquad
q\longmapsto q+2,\qquad E\longmapsto E+1}
\tag{1}
\]

also generically spans, retaining the same `2g` full labels and
their same first-factor support pattern.

### The explicit new two-column sector

Write `B_new=B direct-sum F`, `F=<f_0,f_1>`. Put every old
B factor in the old summand. Old full points automatically
contribute their B-arms into `F`; their first and C-arms, and
all old auxiliary arms, remain in the old summand. The new
sector has dimension `2g*2*3=12g`.

Fix bases `(u_0,u_1)` in each group and `(e_0,e_1,e_2)` in
`D`. To exhibit a nonzero new-sector minor, choose:

| Contribution | Actual factors or arm |
|---|---|
| Old pure point in group i | first factor `u_0`, D factor `e_0`; use its B-arm `u_0 tensor F tensor e_0` |
| Old mixed point matched to i | first factor `u_0+u_1` in group i, other allowed components zero, D factor `e_1`; use its B-arm |
| Two new C-only pairs in group i | `u_1 tensor f_0`, `(-u_0+u_1) tensor f_1`, each tensored with all D |
| One new shared first-arm-only label | `y=f_0+f_1`, `z=e_2`; its first arm is the whole `A tensor y tensor z` |

This uses exactly two new C-only labels per group and **one**
new external label in total. The latter supplies its two first
coordinate arms to each group through the same actual `y,z`.

The matched specialization is allowed in the support parameter
space; zeroing other allowed components is used only to witness
that a polynomial minor is nonzero. Subsequently all permitted
components can be made nonzero on a further open set.

Here is a complete dual calculation in one first-plane group.
The two C-only pairs force the conormal to have row form

\[
Q=w_0\otimes f_0^*\otimes\eta_0
  +w_1\otimes f_1^*\otimes\eta_1,
\quad w_0=(1,0),\quad w_1=(1,1).
\tag{2}
\]

The pure B-arm gives `eta_0(e_0)=eta_1(e_0)=0`. The one
shared external label gives
`w_0 eta_0(e_2)+w_1 eta_1(e_2)=0`; since `w_0,w_1` are
independent, both coefficients vanish. The matched mixed
B-arm gives

\[
\eta_0(e_1)=0,\qquad2\eta_1(e_1)=0.
\tag{3}
\]

Thus `eta_0=eta_1=0` over C. The same factors work in every
group, so the new sector is full. The counted dimensions are
`4g` old B-arm dimensions, `6g` new C-only dimensions and
`2g` new first-arm dimensions, exactly `12g`.

The corresponding one-group literal matrix is 12 by 12 with
integer determinant `-2` in the column ordering of `verify.py`.
The displayed symbolic annihilator proof proves its invertibility
without relying on that computation. The direct sum gives a
minor with determinant equal to a sign times `2^g`.

### Compatibility with the old full-point factors

The witness above does not require the old spanning system to
have already used these particular pure or mixed first and D
factors. Instead consider one irreducible product of all actual
old and new factor variables, with the prescribed support
subspaces. A nonzero old full-rank minor remains a nonzero
polynomial after pullback to this product. The new-sector
minor is separately nonzero by (2)–(3), and its required old
first and D factors are free coordinates of the same product.
Their product is therefore nonzero.

At a point where both minors are nonzero, the old and new B
sectors are a direct sum: old B factors are in `B`, and all
new factors are in `F`. Hence the combined original arm
system spans. Nonzero vectors, distinct own first directions,
and the nonzero allowed components of every mixed vector can
be imposed simultaneously by further nonempty opens. This
proves (1) while preserving the shared-factor quantifiers.

## 2. Three fixed actual bases

For each `g in {3,4,5}`, take

\[
\dim A=2g,\qquad B_0=4g-1,\qquad \dim D=3,
\qquad q=B_0-1,\qquad E=0.
\tag{4}
\]

There is one pure full point per first-plane group, and mixed
label `alpha` is supported on groups
`alpha,alpha+1,alpha+2 modulo g`. This contains the matching
`alpha -> alpha`. There are `2g` full points and `g(B_0-1)`
C-only pairs. Their parameter budget equals the ambient
dimension; these are precisely the three-column cores from
the previous reduction at first dimensions 6, 8, and 10.

The following are exact fixed-base certificates. At each row,
the same integer factors were used at both primes.

| g | Core format | Full points | C-only pairs | Ambient/full rank | Selected minor mod 1009 | Selected minor mod 1013 |
|---|---|---:|---:|---:|---:|---:|
| 3 | 6 by 11 by 3 | 6 | 30 | 198 | 222 | 72 |
| 4 | 8 by 15 by 3 | 8 | 56 | 360 | 289 | 374 |
| 5 | 10 by 19 by 3 | 10 | 90 | 570 | 357 | 436 |

The fully specified, small generator in `verify.py` uses
`Random(351277+a)` for `a=2g`. In each group the `B_0` pure
pairs have first coordinates `(1,j+1)`, `0<=j<B_0`, and
integer B factors in `{1,...,97}`. Only the last is a full
point; the others contribute only C-arms. Mixed components,
B factors and D factors are generated in the prescribed
three-group support order. The code includes the exact arm
assembly and modular integer elimination. It records nonzero
selected-minor residues and hashes of their reproducible
column lists, not floating-point ranks.

The first two integer-factor hashes match the previously
published finite core controls. The third fixed base has hash
`18cceadb8d83de3c088650489a7c9bb6ca486d1667a4841370c298521fb6b2ed`.
There are no rank-dependent retries. A nonzero minor modulo
one prime is enough to show that this integer minor is
nonzero over C; the second prime is a separate exact control.

Thus (4) supplies three genuine nonempty spanning opens.
The result below is computer-assisted only at these three
fixed bases. Its unbounded dimension step is the symbolic
growth theorem, not an extrapolation of the table.

## 3. Uniform cluster cores at an arbitrary total size

Fix a total number `s>=3` of first-plane groups. Every such
integer is a sum of 3, 4, and 5:

- if `s` is divisible by 3, use only clusters of size 3;
- if `s=1 mod 3`, use one size-4 cluster and size-3 clusters;
- if `s=2 mod 3`, use one size-5 cluster and size-3 clusters.

The second and third cases start at 4 and 5, respectively.
Use the local three-consecutive-group support cycles within
each cluster. Every mixed label involves exactly three planes,
and every plane is incident to exactly three mixed labels.

Consider a cluster containing `g in {3,4,5}` planes. Starting
from its base (4), apply the growth theorem exactly `2(s-g)`
times. The resulting dimensions and label counts are

\[
\boxed{\dim A_{\rm cluster}=2g,\quad
\dim B=4s-1,\quad q=4s-2,\quad E=2(s-g).}
\tag{5}
\]

Its pure and mixed full points still number `2g`. Its external
first-arm-only labels number precisely the `2(s-g)` full
points of all the other clusters.

This identification preserves actual common labels. In the
global core, an outside full point supplies its entire
first arm into the chosen cluster. Its long arms lie in its
own first-space cluster and do not enter this one. Conversely,
each C-only pair belongs to its prescribed plane and thus
contributes only to its own cluster. The output is the direct
sum of these cluster spans.

For a fixed cluster, the global factor projection onto its
local data in (5) is surjective: internal first components
and pairs are free, and all outside full-point B,D pairs are
free regardless of their own first-factor supports. Each
nonzero local minor therefore pulls back nontrivially to the
same global supported factor space. Their finite product is
nonzero. It follows that the **entire actual core** spans for
every `s>=3`:

\[
\boxed{(\dim A,\dim B,\dim D)=(2s,4s-1,3),}
\tag{6}
\]

with `2s` full points and `2s(2s-1)` C-only pairs, all in
the specified planes and mixed supports.

## 4. Completion of the original sister family

Set

\[
a=2s\ge6,\quad b=2a-1,\quad c=3a,
\quad r=a^2.
\tag{7}
\]

Use the preceding three-dimensional C-cell reduction, with
`a-1` ordinary cells and one core cell. It puts two pure
points from each first-plane group in every ordinary cell,
and one pure point per group plus all `s` mixed points in
the core cell. Each group consequently has exactly `b`
pure points, and the total label count is exactly
`sb+s=a^2=r`.

The proof that ordinary cells span uses only that each mixed
label involves three distinct planes and that each plane has
three incident mixed labels. It therefore applies unchanged
to the bounded-cluster support pattern above. The new core
minor is nonzero by (6). It pulls back to the same original
factor space: the C-only pairs in the core are exactly the
pure full labels placed in the other C cells, whose first
and B factors remain shared. Taking the product with the
ordinary-cell minors gives a full original tangent span.

**Uniform completion theorem.** For every even `a>=6`, the
format `(a,2a-1,3a)` at `r=a^2` admits an actual full tangent
witness with `a/2` first-plane groups, `2a-1` pure own points
per group, and exactly `a/2` mixed points, each supported on
exactly three groups. No extra original points are used.

This proves a three-support existence theorem for every size.
It does not prove that the single long consecutive-cycle
pattern in the preceding note has a nonzero determinant for
every size. We have changed that auxiliary support choice to
a disjoint union of cycles of sizes 3, 4, and 5.

## 5. Sharpness within this fixed-axis construction class

For (7), put `L=b+c-2=5a-3`. The exact pair conormal at the
fixed total number `r=a^2` is

\[
F_2(t;r)=
\begin{cases}
L(2a-t),&0\le t\le b,\\
2a,&t=b+1=2a,\\
0,&t\ge b+2.
\end{cases}
\tag{8}
\]

The last line follows since the expression at `b+2` is
`5-a<0` and promotion cannot increase conormal dimension.
The successive slopes in (8) are
`-L,-(3a-3),-2a,0`, in nondecreasing order, so the sequence
is discrete convex. As in the preceding allocation proof,
singleton groups can be merged into pairs without worsening
the maximal partial rank.

If `k<=s` labels are reserved as mixed, convex balancing of
the remaining `r-k` pure labels among the `s` pairs gives
the minimum partial conormal

\[
\delta_{\min}(k)=a^2+(3a-3)k.
\tag{9}
\]

Since mixed long arms contribute at most `kL` dimensions,
the final conormal for `k<s` is at least
`a^2-2ak=2a(s-k)>0`. Thus `k>=s` is necessary. At `k=s`
full span must attain the minimum partial conormal `sL`.
The strict slope increase at `t=b` in (8) forces every paired
pure count to be exactly `b`: any count above `b` and a
compensating count below `b` strictly increases the conormal
over `sL`. With these exact counts, the retained C-gradient
capacity bound forces each mixed point to meet at least three
blocks. The construction of
Section 4 attains both requirements simultaneously.

This is a sharp result for the fixed smallest-axis one/two
block model, not a new claim that this generic-rank family
was previously unknown. Splitting the largest axis `3a`
into `a` three-dimensional groups, with `a` own marks in
each, already invokes the
[retained exact triple theorem](../../uniform-satellite-overmark/PROOF.md):
`H=a(a-1)`, `L'=3a-3`, and `3H-aL'=0`.

## 6. Verification and unresolved scope

`verify.py` directly rebuilds all three fixed integer base
systems and their selected minors, and checks the integer
growth-tile determinant. It saves only code, rank/minor
records and factor hashes. Its generation agrees exactly
with the retained two smaller base controls, while the new
size-five base closes the only remaining cluster residue.

The mathematical unbounded argument is Sections 1 and 3;
the three fixed bases are exact finite arithmetic. No
geometric Lean formalization is supplied. This result does
not prove arbitrary first-axis mixed-map injectivity, the
single long cycle for all sizes, or the full Friedland
conjecture. The same-label restrictions in every reduction
have been kept explicitly throughout.
