# Five-slice partial tangents with every external prefix

2026-12-08 JST. This is a paper proof with finitely many exact modular
templates. It extends the repository's variable-first-dimension
satellite construction from the own-tangent statement to optimal external
first-arm interpolation for first dimension five. It is not a Lean proof
or an assertion that every critical Friedland format has been resolved.

## 1. Statement

Work over C. Let `dim A=5`, `dim B=dim C=m`, and choose `t >= m`.
Set

\[
q=\left\lfloor\frac{t-m}{3}\right\rfloor,\qquad
p=t-m-3q\in\{0,1,2\},\qquad v=m-2q-p.
\tag{1}
\]

**Theorem.** If `v >= 5`, then `t` general full affine Segre tangent
spaces and `E >= 0` general external first-only arms
`A tensor y_e tensor z_e` have conormal dimension

\[
\bigl[5m^2-t(2m+3)-5E\bigr]_+.
\tag{2}
\]

All three arms at every own point are included. An external arm has its
own actual long pair; the same pair is used in all five of its coordinate
rows. In particular, arbitrary independent entries are not substituted
for an external evaluation. A simpler sufficient range is
`m <= t <= floor((5m-17)/2)`; (1) is the exact condition proved here.

The dimension count gives the lower bound in (2). Put
`D=5m^2-t(2m+3)`. In (1),

\[
D=3v(v-1)+p(4v+p-6)+q(6v+2p-15)>0.
\tag{3}
\]

It suffices to construct a tuple and an ordered list of external probes
whose every prefix gives rank gain `min(5E,D)`.

## 2. Block decomposition

Write `v=v0+5j`, where
`v0=5+((v-5) mod 5)` belongs to `{5,6,7,8,9}`. Split both long spaces
identically into:

- one anchor of width `h=v0+p`, carrying `t0=v0+2p` own points;
- `j` ordinary width-five blocks, each carrying five diagonal coordinate
  own points with independent variable first factors;
- `q` width-two satellites, each carrying five general own points.

The total width and count are respectively
`h+5j+2q=m` and `t0+5j+5q=t`. When `p=0`, take coordinate long factors
on the anchor, with variable first factors. When `p=1,2`, the anchor's
`t0` own points are fully variable within that anchor.

At zero deformation the tangent rows split into diagonal sectors and
ordered cross sectors. Their generic conormal dimensions are:

| Sector | Conormal dimension |
|---|---:|
| anchor diagonal | `C0=5h^2-t0(2h+3)` |
| ordinary diagonal | `60` |
| two distinct ordinary blocks, one orientation | `75` |
| anchor and ordinary, one orientation | `5(4h-t0)` |
| satellite and ordinary, one orientation | `15` |
| anchor and satellite, both orientations | `10h-4t0=6v0+2p` |
| satellite diagonal or two satellites | `0` |

The finite templates below verify all anchor and ordinary sector claims
used here. The satellite diagonal and satellite-satellite assertions also
follow directly from the prior variable-d proof in
`../../quadruple-satellite-merging/PROOF.md`: five generic radial two-by-two
matrices span all four matrix coordinates, while a cyclic first-factor
basis witnesses full rank in each ordered satellite-satellite cross.
Each condition is a nonzero minor in the actual point parameters, so
conditions involving shared blocks coexist.

Summing the diagonal and ordered cross dimensions gives

\[
D_0=D+15q.
\tag{4}
\]

Indeed, the expected own-tangent dimension formula sums to `D`; the only
negative formal diagonal corank is the satellite value
`20-5(5+4-2)=-15`, replaced by its actual zero corank.

## 3. Literal satellite jets

For each satellite, perturb its long factors only into the anchor:

\[
y_i(\tau)=y_i+\tau\dot y_i,\qquad
z_i(\tau)=z_i+\tau\dot z_i.
\tag{5}
\]

At zero, the local satellite has 45 literal rows, consisting of five
first-arm rows and two rows from each long arm at each of its five points.
They lie in its 20-dimensional diagonal sector and span it. Fix 20
independent rows. Subtract the constant linear combination of these
pivots from every other local row, divide by `tau`, and evaluate at zero.
These operations produce the exact derivative of a constant local
dependence. The divided rows are polynomial in `tau` and lie in the
original tangent row span for every nonzero `tau`.

Their only nonzero new sectors are the two ordered anchor-satellite
crosses. The templates verify rank gain exactly 15 for each satellite.
This removes its entire own-tangent deficit from (4). Different
satellites have disjoint ordered cross supports, so the gains add.
After normalization the conormal dimension is exactly `D`, with one
anchor remainder of dimension `C0` and, per satellite, a cross remainder
of dimension

\[
\sigma=6v0+2p-15.
\tag{6}
\]

The parameters in (5) are actual long-factor tails. No arbitrary receiver
maps are used. A nonzero minor of the original rows together with the
divided rows at zero remains nonzero for some nonzero `tau`, when it is
an original-tangent span assertion.

## 4. All external prefixes: why grouping five satellites suffices

Every ordinary diagonal and every ordered cross involving an ordinary
block has conormal dimension divisible by five. Its finite actual probe
template fills it with a gain of five at each step. These probes can be
supported in their designated single sector.

Write `q=5Q+q0`, with `0 <= q0 < 5`. Partition the satellites into `Q`
packages of five and a final package of `q0`. A five-satellite package
has cross conormal `5 sigma`, divisible by five. Use probes supported in
the anchor plus that package. Modulo the entire anchor diagonal, the
corresponding cross template attains gain five at every prefix until
its `5 sigma` dimensions are filled. All other nonzero components of
these probes lie in the anchor diagonal: satellite diagonals and
satellite-satellite sectors are already full, and no other block is in
their support. Distinct five-satellite packages therefore produce a
block triangular system, with the anchor postponed to the final stage.

The final stage is the joint anchor plus its `q0` remaining satellites,
of dimension `C0+q0 sigma`. A joint template attains
`min(5e,C0+q0 sigma)` for every prefix `e`. Earlier cross packages may
also have anchor components, but their injective cross pivots make the
whole matrix triangular. Thus they impose no extra dependence on the
final anchor columns.

Concatenate the ordinary sectors, the five-satellite packages, and then
the final joint package. Every component before the last has dimension
divisible by five. Consequently *every* global prefix of length E has
rank gain `min(5E,D)`. Extra probes beyond saturation can be arbitrary.
This proves (2) once the finite local inputs are certified.

## 5. Finite exact inputs and common-factor openness

`five_slice_templates.py` constructs and eliminates literal finite-field
rows, with no floating-point rank threshold. Its exhaustive template list
is:

- 75 joint templates: `v0=5..9`, `p=0,1,2`, `q0=0,1,2,3,4`;
- 15 cross-package templates: the same `v0,p`, five satellites, with the
  entire anchor diagonal quotiented out;
- 16 ordinary cross templates: the 15 anchor types against an ordinary
  width-five block, and a satellite against an ordinary block.

The ordinary diagonal is already the joint template `(v0,p,q0)=(5,0,0)`.
The ordinary-ordinary cross is the ordinary cross `(v0,p)=(5,0)`.
The opposite cross orientation follows by exchanging the two long spaces.

All 106 templates passed over both primes 1009 and 1013, including each
individual satellite gain and every external prefix. The JSON files store
the prime, random seed, dimensions and every prefix rank. The source fixes
the deterministic factor generator and the exact elimination algorithm.
These are finitely many fixed-size nonzero-minor certificates; the
arbitrary-width conclusion comes from Sections 2--4, not extrapolation.

For clarity, the projected coordinates in the jet checker retain the
anchor diagonal and every anchor-satellite cross. The omitted sectors
are the satellite diagonals and inter-satellite crosses, which are full
by the preceding actual-sector argument. The local constant dependences
are nevertheless computed from all 20 original satellite diagonal
coordinates before their derivative rows are projected.

Each modular certificate lifts by integer representatives and clearing
the nonzero pivot denominators. Every resulting rank condition is a
nonzero polynomial on the common block-supported parameter space.
Every satellite's five own first factors remain freely variable in that
space. A convenient first-factor basis in an isolated jet or cross
witness is only a specialization proving one polynomial nonzero; it is
not imposed simultaneously on all satellites. Thus the independent
satellite-satellite full-rank opens remain available.
For different packages, the anchor variables are shared, but projection
onto each package's variables is unrestricted within the same anchor
type. Ordinary cross templates likewise use these same anchor/ordinary
parameter types. Hence the finite product of all required nonzero
polynomials remains nonzero. Their open conditions coexist, including
the full satellite-satellite sectors. Probe variables belonging to
different sectors or packages are independent actual long pairs.

Finally, append the normalized rows to the original tangent matrix and
the selected external probes. The constructed zero-parameter maximal
minor is nonzero. At some nonzero deformation parameter it remains
nonzero and all appended rows are original-span members. The dimension
lower bound then gives equality. Nonzero-minor openness proves the
generic statement in the unrestricted actual-factor parameter space.

## 6. A rejected smaller anchor and the scope of the result

The initial coordinate anchor of width four cannot simply be included.
Its four first factors have a common nonzero annihilator `alpha` in A*.
All twelve off-diagonal four-by-four matrices give conormals
`alpha tensor M` supported entirely in that anchor. The satellite
first-derivative rows above are supported only in its cross sectors and
do not see this twelve-dimensional subspace. Each external first-only
probe imposes at most one scalar equation on it. With one satellite the
total conormal after jets has dimension 45, but nine probes necessarily
leave at least three dimensions. The observed rank gain 42 instead of
45 has this characteristic-zero explanation. It is an obstruction to
that specialization, not a counterexample to a generic partial-tangent
formula. Condition `v>=5` avoids it.

The theorem is a new local input relative to the cited variable-d
satellite theorem, whose general-d assertion was expressly limited to
`E=0`. No literature priority claim is made. It neither proves a uniform
single-mixed-point collision determinant nor assumes independent mixed
maps. An application to a new global format must still verify its exact
point allocation and all first-group local hypotheses.

Reproduction, from the repository root:

```sh
OPENBLAS_NUM_THREADS=1 python Friedland/Research/2026-12-08/uniform-collision-receivers/literature/five_slice_templates.py --prime 1009 --output /tmp/five-jets.json
OPENBLAS_NUM_THREADS=1 python Friedland/Research/2026-12-08/uniform-collision-receivers/literature/five_slice_templates.py --ordinary-cross --prime 1009 --output /tmp/five-cross.json
```

Use `--prime 1013` for the second independent field. The archived result
files are `FIVE_SLICE_TEMPLATES_1009.json`, `FIVE_SLICE_TEMPLATES_1013.json`,
`FIVE_SLICE_ORDINARY_1009.json` and `FIVE_SLICE_ORDINARY_1013.json`.
