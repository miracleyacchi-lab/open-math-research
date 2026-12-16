# Fixed-paper map for the 13–24 field assembly

This is an audit of the proof interfaces, not a proof of the fields
still open in Lean. It reads the integration at
406860f29b06ae98dba887dbedf753496ea0803d, the TWELVE package at
1660eff1a996e3ec08a68beabc19a621409667b0, and their named SECOND,
THIRD, HIGHER and CORE_FANS inputs. See PINS.tsv. Do not infer a
compiled field from the arXiv/working paper's mathematical closure.

Notation: Strict means (4≤ a≤ b<c<(a-1)(b-1)), (L=a+b-2),
(R=⌈ abc/(L+c)⌉), (E=ab-R). The formal bridge is
SpanAt in Target.lean (genuine complex tangent span) to GridSpan
(original D=2abc+1, all factor arrays before the universal tensor).
The inclusive upper equality is separate and plays no role here.
The latest A16 certificate removes 1,148 disjoint keys / 4,348 formats
from the prior residue. The prior explicit gate union plus that batch
leaves 13,281 keys / 76,407 formats; these are scoped, not global counts.

## 1. Proven narrow fields: retain the checked interface

Take (W:13≤ a≤24) and (a≤ b≤64). In the partition below
the strict (c) inequalities always remain in force.

| Paper branch at 406860f | Exact range in W | Existing family theorem | Status |
| --- | --- | --- | --- |
| **LOWER + PACKETS31** | (L+5≤ c≤2L-6) | Packet.Lower26.smallLower (MidLowerResult), from lower_grid | 26,430 covered. Its Lean statement does **not** assume (E>3b); the inequality happens automatically there. |
| **LOWER34 + EXCEPTIONAL_COLUMNS, above THIRD** | (b≤34, c≥2L-5, E>3b) | SplitBatch27.Narrow.smallUpper34 (NarrowFinal28) | 25,726 covered. Do not assume the full prose heading of LOWER34 is that theorem: the prose also invokes THIRD when (E≤3b). |
| **UPPER35, above THIRD** | (35≤ b≤64, c≥2L-5, E>3b) | SplitBatch27.Upper35.smallUpper35 (U35Final) | 77,642 covered. The prose includes a separate reference to THIRD, not a Lean proof below the deficit cut. |
| **Short/diagonal + FIRST_GAP–FOURTH_GAP** | (c≤ L+4) | Middle29.Early.first_band39 (PairWingLight39) | 11,296 covered. This supplies only W's share of PaperInputs.early, not the unbounded field. |

The exact cuts are (c≤2L-6) versus (c≥2L-5), and
(b≤34) versus (b≥35). No endpoint is dropped by using Nat
expressions (c+6≤2L) and (2L≤ c+5).
MiddleFinal28 composes the first three exact field statements into
official_iff_without_narrow_middle28. MiddleEndpoint29.interior
constructs actual GridSpan; Early53Reduction joins the early band and
uses upper plateau endpoints for the surviving keys. The early strip
is not part of the three-field count (129,798).

The *paper* LOWER divides into positive, divisible and reduced
denominator tests, then genuine split ladders, centered/Hall routing,
and 31 explicit unguarded or charged packets. PACKETS31 uses the
ordinary dependencies at the full recipient **before projection** to
supply each charged coefficient quotient; then it simultaneously
installs the charged and plain receiver rows on one open. Its seven
cases using ordinary dependency charges are not unverified assumptions
inside the existing unconditional Lean field. Do not rebuild these
individual witnesses to re-close the already typed range.

For the two upper paper branches, the contact exclusion and the genuine
joint record use the **same** k. The UPPER35 ordinary, extra-core,
marked and mixed ordered group tests are followed by THIRD with the
CROSS_COST §1 loss; whole intervals use scalar bounds and the remaining
endpoint integer test uses projection within the same (R). LOWER34
also uses nested transpose/self tests and concentrated columns:
EXCEPTIONAL_COLUMNS handles an ordinary column first (§2) and then
couples the surviving exceptional columns (§3). Its original and
transposed (p=k) local self test is explicit; the MARKED scalar
hypothesis (k<a) is not extrapolated. Cofactor/lift conditions are
open in genuine tangent-product parameters, not abstract independent
receiver ranks. The existing Lean fields certify the **conclusions**;
no assertion that every auxiliary paper proof was transcribed
line by line is required or made.

## 2. The finite missing field is an instance of SECOND + THIRD

After the four lines in §1, the exact paper complement in W is
(c≥ L+5, E≤3b), which forces (c≥2L-5) for (a≥13).
It contains 224,761 formats before using the later Lean coverages.
Of these, 127,798 meet (E≤2b) and 96,963 meet
(2b<E≤3b), by the exact finite arithmetic in domain_count.json.
These are sizes of the original disjoint partition, **not** the latest
number of currently open Lean cases.

* **First deficit part: WIDTHFREE_SECOND §§1–4,6 (770ee673).**
  Born under (a≥7,E≤2b), after the archived easy cuts use
  the actual marked quotient: joint derivative records with fixed
  crossed cells, the common core, and the scalar reserve with spare/no
  spare rows. In this narrow box (b<350), so use the bounded-selector
  arithmetic of §6 once the theorem that realizes each chosen joint
  record is formalized; the unbounded cutoff §5 cannot be used here.
  The §6.1 exact genuine Gale-test path has its own constructed
  matrices and pullback; it is not mere scalar case enumeration.
* **Second deficit part: THIRD §§1–4 (86a6ee84).**
  Its nominal theorem is (a≥8,E≤3b), not all a. In W we are
  in its bounded branch (9≤ a≤ b≤64,c>L,2b<E≤3b);
  the b≥65 HIGHER branch and the a=8 special case are not this branch.
  Reuse the frozen positive, divisible, normal, and reduced tests
  before generating any new finite witnesses. A surviving selector
  record is MARKED, HIGHER, or the specified FIVECORE/POLES core
  with the scalar reserve. Couple that *actual* record to exactly one
  scalar or integer exclusion. Apply the C rank branch only to its
  designated upper endpoints (THIRD has 2,282 such endpoints in its
  **larger** bounded box, not 2,282 endpoints in our current residue).
  Preserve the reduced terminal run and the upper plateaux.
  Checked scalar bounds at a smaller endpoint and a projection from
  an actually spanned larger endpoint are different arguments.

For the paper-first Lean path, implement the reusable terminal
implications record → contact exclusion → SpanAt before replaying
the selector. The record is a quotient of the span of actual pair
products including marked products, with source/target differential
conditions and all crossed identifications. A full-rank differential
check yields the required open/dominance only after identifying the
target space and a common parameter space. The large-contact branch
must retain genuine moving-support and crossed-cell incidence
dimensions (THIRD §3 (1)–(3), especially the distinct-pair bound
`min(g, max(0,E-2(L-1)))`). Do not assume a general family of planes,
or accept a `Contact` axiom or an abstract numerical hypothesis as
a proof of SpanAt. Exact grid construction for the selector's rank
tails can use existing sparse/quotient certificates at their literal
ranks. A reusable family of actual differential/rank witnesses is
more useful here than probing more individual tensor parameters.

Later Lean results already cover special portions of both deficit
branches, and Middle53 reduces W to a finite list of checked
constant-rank queries; reuse those verified witnesses for any overlapping
selector key. Results labelled as C in the saved mask/overlay packs
only index that reduced list. Neither E≤L+6, the finite subset of
E≤3b, nor the full narrow middle box is the universal
PaperInputs.smallDeficit (all Strict axes with E≤3b). To fill that
literal field the paper uses width-free SECOND/THIRD, and separately
the earlier low first-axis theorems where THIRD starts too high.

## 3. Exact missing smallWide branch: TWELVE's *assembly*, not a=12

PaperInputs.smallWide is all Strict with
(13≤ a≤24, 65≤ b), no condition on (c,E) beyond Strict.
TWELVE.md at 1660eff1 is just the a=12 closure; its individual 1,110
finite terminal witnesses do not prove these axes. Use the third line
of TWELVE's **PROOF.md** (12≤a≤24,b≥65), restricted to 13–24:

1. At b≥600, use the earlier (9≤ a≤24,b≥600) all-c
   theorem of 5c588297.../nine-ten-and-core-fans/PROOF.md item 2:
   short or THIRD first; NINE_TWENTYFOUR for (0<t=c-L≤3b/4),
   SEAM_9_24 for its adjoining (3b/4≤ t, c≤2L-6) range;
   CORE_FANS for (c≥2L-5). The last core is genuine dominance
   by determinant-one subdivisions and real slot lifts, not
   extrapolation from the narrow W certificate atlas.
2. At 65≤b≤599 use (c≤ L+4) and (E≤3b) via the archived
   proof gates, independently of the smallWide conclusion. For the
   remaining (L+5≤ c≤2L-6) use NEAR12 plus SPLIT_LADDER
   (the **NEAR12** width statement covers 12≤a≤24, even though
   its name is short). Keep exact packet/receiver ownership.
3. At (c≥2L-5), use MARKED_ATLAS for 65≤b≤273, with the
   ordered marked-group differential; NARROW_FANS for 274≤b≤599,
   which uses CORE_FANS and its explicit extra core fans. No
   interpolation or extrapolation fills b=273/274 or b=599/600.

The narrow W rank families apply nowhere at b≥65. An incomplete
`smallWide` should not be treated as filled by verified scattered
wide fee or diagonal results. Shares of the wider work are assigned
to the wide worker; this packet only defines the boundary and
requires all unhandled branch combinators on their written hypotheses.

## 4. What to compile next

Prove a middle finite closure from existing fields and a witness
provider for the exact enough SECOND/THIRD branch (or its verified
endpoint subset), without first requiring the unbounded smallDeficit
field. The global paper assembly separately needs all of smallWide
and the other first axes. Retain the exact H3 residual equivalence
and do not silently assume a full field in a definitional alias.
The first new compiler chunk should be a general implication on a
fixed realized marked record or a verified selector terminal, not
a round of random rank probes. Build the definitions/differential
identity, common-open lifting, contact bound, and selector/certificate
replay as separate modules. This honours the shared resource guard.
