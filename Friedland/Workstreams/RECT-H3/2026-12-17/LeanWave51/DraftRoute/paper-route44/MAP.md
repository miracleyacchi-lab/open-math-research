# Exact Lean field map for three branches of 406860f

The immutable integrated proof is `406860f29b06ae98dba887dbedf753496ea0803d`,
`Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/{PROOF,DEPENDENCIES}.md`.
Use the exact `PaperInputs` in `paper/Lean/Target.lean` (bytes pinned
separately). In this directory unqualified paper paths are relative to
`Friedland/Workstreams/RECT-H3/2026-12-16`.

For all targets (Strict(a,b,c)), (L=a+b-2),
(R=\lceil abc/(L+c)\rceil), (E=ab-R), (t=c-L) (nonnegative
natural subtraction only in branches where `c>L`). Each terminal
below is `GridSpan a b c (expected a b c)` or `SpanAt a b c` at these
same original dimensions and rank. Checked GridSpan terminals convert
to complex witnesses by the existing `complex_of_grid`; the reverse
uses `Target.grid_of_complex`. Do not change `PaperInputs` to a
restricted complement, even though a different coverage theorem could
use weaker fields.

## `smallWide`: exactly 13≤a≤24, b≥65, all strict c

Source of this field is **TWELVE integration**, not `TWELVE.md`'s
single first-axis-12 theorem. At `1660eff1a996e3ec08a68beabc19a621409667b0`,
`twelve-sixtyfive-and-seam-atlas/PROOF.md` third bullet gives the graph:

| Terminal predicate in addition to the field's assumptions | Original proof input | Necessary formal object |
|---|---|---|
| `c≤L+4` | frozen short/diagonal, FIRST_GAP…FOURTH_GAP | typed `early` actual-grid witness, not Middle's b≤64 witness |
| `E≤3b` | width-free THIRD as below | `third8` (or only `third13` for this field) |
| `65≤b≤599`, `L+5≤c`, `c+6≤2L` | TWELVE/`NEAR12.md`, `SPLIT_LADDER.md` | checked exact constant-rank interval selectors, selected real receiver rows, balanced unguarded ladder |
| `65≤b≤273`, `2L≤c+5`, `E>3b` | TWELVE/`MARKED_ATLAS.md`, `MARKED_FAN.md` | exact 86 type catalog, 780 ordered joint derivative systems, quotient openness, genuine contact exclusions |
| `274≤b≤599`, `2L≤c+5`, `E>3b` | TWELVE/`NARROW_FANS.md`, `CORE_FANS` §1 | 78 additional fixed auxiliary systems, determinant-one subdivisions, interval gates |
| `b≥600`, `L+5≤c`, `c+6≤2L`, `4t≤3b` | `first-gap-and-widthfree-third/NINE_TWENTYFOUR.md` at `86a6ee8426471beec4089b22aa4eda229bd8e4aa` | bounded-loss incoming core and simultaneous completion on the actual transport family; §4 reusable |
| `b≥600`, `3b≤4t`, `c+6≤2L` | `nine-ten-and-core-fans/SEAM_9_24.md` at `5c58829710602c07debca018ee104c7769434c83` | altered cyclic discrepancy, nonzero shift selector, retained genuine slot ranks |
| `b≥600`, `2L≤c+5` | same commit `CORE_FANS.md` | 76 fixed auxiliary systems, all ordered source/target pairs, determinant-one interval reuse at all widths |

Direct proof partitions first by early/THIRD, then b=599/600, then
c=2L−6/2L−5. At b≤599 upper flank changes atlas at b=273/274 with
no integer gap. At b≥600 lower flank compare `4*(c-L)≤3*b` and
`3*b≤4*(c-L)` (do not use differently rounded endpoints). The marked
and narrow row witnesses can be instantiated at a=12 for `firstAxes`
when appropriate, but fulfilling `smallWide` does not require reproving
any a=12-only selector. TWELVE's `SIXTYFIVE` is about large **first**
axis ≥65, not the middle-width bound 65 in `smallWide`.

Lean blocker is not just a C replay. Proof must attach every finite
matrix to one typed genuine record, prove actual full rank there, and
then use a common parameter space/derivative free-cell transfer.
Do not assemble independent open choices of crossed columns. Middle's
three known bounded b≤64 fields, density-two fee charts, and q-chain
unit layer are not whole-field substitutes. The a=13 odd seed adds a
separate partial route; most of this partition is not the fee layer.

## `outer`: exactly 25≤a≤47, b≥400a, all strict c

TWENTYFIVE `PROOF.md` (commit `fc29f194675232a073a87817aef5ecbf99bffc40`)
item 2 refers to the already established full linear-width result in
`seven-eight-closure/PROOF.md` at `b505b83240697dd4a9fd9153709471ad18f56122`.
Do not route this field through BRAID_WINDOW, which requires **b<400a**.
With `early` supplied, take `L+5≤c`; compare `3t≤b` or `b≤3t` without
rounding either condition, including equality as available on both sides.

1. `LINEAR_NEAR.md` applies on `3t≤b`, `1≤t`, `25≤a<100`, `b≥400a`.
   In the actual field `a≤47`. For `t≥30` §1 uses the balanced
   binary WIDE construction with actual regular/private slot and
   independent-representative rank tests. For `5≤t≤29`,
   §§2–3 use G49B when owner remainder h vanishes, near-diagonal
   four-owner criterion at its exact ceiling equality, else 1–3
   integer donor sizes with exact weighted count identities and
   predetermined all-allowed-edge reservation of `a+17`, then
   residual Hall and local CUBEROOT/SECTOR. Retain the smaller-axis
   case only; do not formalize the ≥100 repair nor `t=1,2,3,4`
   here when early already proves these. In particular the residual
   Hall proof for `25≤a<100` is not the large-first circular
   permutation construction. Finite comparisons at a=25,99 bound
   a concave quadratic and are not rank evidence.
2. `LINEAR_MIXED.md` applies on `b≤3t`. Route `E≤2b` to SECOND (or use
   `smallDeficit` for `E≤3b`). On remaining branches, for `40≤a≤47`
   and `Q=E/L≤a/4`, the paper uses `FOLDED_CROSSES` via
   `b≥a²` and a genuine contact/slot criterion. For `25≤a≤39`
   use half-integer `Y=E/b` intervals and one asymmetric group,
   §§2.1,3 ordered-pivot/mixed growth. For `40≤a≤47, Q>a/4`
   use integer intervals, five simultaneous nodal groups and §§2.2,3
   short selection. One- vs five-group residual is keyed at a=39/40;
   the low-Q region is its own prerequisite and the ≥240 path is
   outside this field. Convert floor/ceil interval margins using
   exact rational/integer certificates, not sampled real widths.

Critical blocker on the right is the **actual** fixed-mark incidence
and nodal quotient specialization feeding MIXED_GROWTH, particularly
moving-plane and common minimizing subcode, not a dimension-only upper
bound or a numerical inequality at one width. Design owns
braid/projective/centered/upper47. Its current `E=2L+1` chain witnesses
are independent and cannot fill `outer` for arbitrary E.

## `smallDeficit`: exactly all strict axes with E≤3b

THIRD at `86a6ee8426471beec4089b22aa4eda229bd8e4aa` explicitly starts at
**a≥8**, not a≥4. Join a=4..7 via separately proved first-axis terminals.
A noncircular implementation exposes `third8` (or `third9` and the
separate a=8 POLES/BAND application); low-axis proofs can use the
restricted THIRD gates where valid but may not import an assumed whole
`smallDeficit` to derive themselves. If using `firstAxes` to close the
low axes at final assembly, build it from its actual lemmas and the
restricted THIRD, not from a mutually defined field. One can also use
`firstAxes` on all a≤12 and build `third13` for the remainder.

- `c≤L`: archived short witness (the exact `early` theorem suffices).
  Current complete short witness only a≤12, not a generic all-axis
  theorem. Existing full `E≤L+6` can be used as an independent fast
  guard, leaving the genuine range `L+7≤E≤3b`.
- `E≤2b`: `full-second-width-and-small-axis-closure/PROOF.md` item 1 at
  `770ee67351d44ac9d36489d8f7579c205863e9e1`, with SMALL_SEAM for a=5,6
  as needed and `WIDTHFREE_SECOND.md` for a≥7. The latter's b≥350
  reasoning uses actual split scalar reserve and common core §§1–5;
  b<350 uses grouped exact Gale certificates at unchanged R (349
  groups / 921 selected candidates after old gates in that proof).
- a=8, E>2b: POLES for b≥78 (seven genuine rows realize six arbitrary
  core planes, one fixed 27×25 check; actual application a=8); BAND
  is the bounded fallback. This branch is unnecessary if a=8 is
  supplied by independently constructed firstAxes.
- a≥9, b≥65: `five-rows-and-third-width/HIGHER.md` (statement includes
  the earlier E≤2b result). New work is `2b<E≤3b`, after the short,
  diagonal, normal and AXIS_SUM gates. §§1–3 require actual generic
  defect movement for both `p=c` and (p<c\), simultaneous selected
  marked records, quotient reserve and split scalar interpolation;
  the remaining scalar inequalities are exact interval checks. No
  upper bound on b or a is implicit. The reference `SECOND.md` in
  THIRD/HIGHER is a name for `WIDTHFREE_SECOND.md` §§1–3, not a second
  unlocated dependency; audited names/content at the named revisions.
- a≥9, b≤64: THIRD §§1–4 uses `9≤a≤b≤64`, `c>L`, `2b<E≤3b`, exact
  r=ab−E interval closure. Normal/positive/divisible/reduced can reuse
  existing authorized grid terminals; marked/higher/fivecore/poles
  are genuine record inputs to scalar/integer exclusions, and `rank`
  rows need actual modular Gale witnesses. A projection of maximal c
  is only allowed if the same expected r is proved throughout that key.
  Middle owns the b≤64 finite branch for 13≤a≤24 plus previously
  finished interior/early boxes. Exact field also includes a=25…64
  at b≤64, which is not covered by Middle's narrower box. Any reuse
  of `outer` here is impossible (b≤64 contradicts b≥400a).

**One typed implementation policy:** prove smaller scoped theorems
with `GridSpan`, then lift to the exact `SpanAt` fields with
`complex_of_grid`; use the literal official `Strict` hypotheses and
`expected`, `deficit` definitions. An assembly file with propositions
as parameters is only a type-level coverage proof, not a complete Lean
proof of these three geometric fields. No field is marked solved in
this audit. No unrequested recompilation or finite sweep was run.

`Coverage.partition` consumes `firstAxes` and `largeFirst` before early,
then early and low deficit before the three width regions. The exact
structure fields nevertheless retain their stated broad types. This is
why `wide_field` and `outer_field` in the draft explicitly reuse the
other proved inputs for duplicate boundary cases. Do not rely on
`largeFirst` to prove `smallDeficit` for a≥48 if the formalization of
FORTYEIGHT itself invokes THIRD for E≤3b. The FORTYEIGHT proof explicitly
starts in the residual E>3b, so this is a concrete dependency risk.
