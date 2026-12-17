# Official H3 backward audit: rows 1–7

Basis: cb28a4c, PaperProofFromH3/Main/PROOF.ja.md §§1–5; source pins
in frozen 406860f, complete-rectangular-h3/DEPENDENCIES.md.
All paths relative to Friedland/Workstreams/RECT-H3. Strict H3 only.

## Common forward implications of the backward graph

Leaf witness → full rank of literal R-mark Jacobian at one placement →
one nonzero integer maximal minor → coordinate interpolation on
{0,…,2abc} → marks independent of every complex target → GridSpan.
The leaf witness can use: (A) true tangent elimination/determinant,
(B) exact rank of the actual tangent mod p, or (C) actual common
record differential and contradiction for every possible conormal.
A scalar inequality or an auxiliary modular differential alone is
not a leaf. Same-R dimension projection is applied to the true
Jacobian before bounded-grid interpolation, not to a pre-bounded
witness. Rank span of the third velocities is W⊗C even if rank W<R;
any leaf using dim quotient=E must prove independence of R pair marks.

## Disjoint selectors and terminal prerequisites

| Row, after excluding earlier predicates | Immediate paper node → minimal terminal inputs | Status here |
|---|---|---|
| 1: c≤L+4 | c<L: short theorem 1143b1e8 → G59/G60/SHORT_PACKET & SMALL_Y & TWO_EXCESS/SHORT_63_PLUS/G63 (a thresholds 11,14,63,581); c=L: BOUNDARY at 406860f → sliced matching for even factor, odd simultaneous representatives or actual two modular tangent witnesses; c=L+1,+2,+3,+4 respectively FIRST_GAP 86a6ee84, SECOND_GAP 6ca201c9, THIRD_GAP 141001c1, FOURTH_GAP 43bae360 → actual residual/exact packet or the specified finite complements | Exact scope matched; not all terminal proofs replayed. A result about finite transport within third gap cannot replace the whole third gap, much less row1. |
| 2: 4≤a≤12, c≥L+5 | FOUR 58927f72 even/odd rank; FIVE 72f08c7b actual MIX/REP and 29 fixed-R ends; SIX 770ee673 actual split/mixed, finite GAP inclusions; SEVEN/EIGHT b505b832 BAND, EXTRA and genuine SIX-type transfer/POLES/FIVECORE; NINE/TEN 5c588297 finite BAND and FLANK; ELEVEN 43bae360 actual upper record, lower seam, narrow BAND; TWELVE 1660eff1 FOUR_SLOTS, NEAR12/lower seam, narrow BAND | Earlier LOCAL-DISPATCH §B has exact internal width endpoints. Includes both parities. Old mathematical certificates are not arbitrary-width Lean results. |
| 3: a≥13,c≥L+5,E≤3b | THIRD 86a6ee84 → width-free SECOND for E≤2b; remaining finite 9≤a≤b≤64 by BAND; b≥65 by HIGHER with actual common record and contact exclusion | a=8 special POLES not needed here. BAND modular elimination is at the literal tangent; HIGHER needs a true generic conormal, not a fixed auxiliary subspace assumed transverse. |
| 4: 13≤a≤24,b≥65,c≥L+5,E>3b | TWELVE 1660eff1 integrated wide clause → 65≤b≤599 lower NEAR12 (SPLIT_LADDER); upper MARKED_ATLAS through 273 then NARROW_FANS; ≥600 NINE_TWENTYFOUR through t=3b/4, SEAM_9_24 through t=L−6, CORE_FANS from c=2L−5 | No gap at 273/274 or 599/600. Constructive lower and upper record use different rank mechanisms. |
| 5: 13≤a≤24,b≤64,L+5≤c≤2L−6 | LOWER 406860f → canonical/divisible/reduced/centered/Hall/split/extra and PACKETS31 → FIRST_GAP §1+THIRD_GAP §1+SPLIT_LADDER §§1–4 | Selector C independently replayed; PACKETS31 numeric decoder C independently replayed. Same-real-layout bridge below. Other LOWER gates inherited. |
| 6: 13≤a≤24,b≤34,c≥2L−5,E>3b | LOWER34 406860f → positive/divisible/reduced/genuine known contact exits, plus EXCEPTIONAL_COLUMNS actual full-record → exact col/exceptional/cell systems + contact exclusion | All four fixed shards needed for 3031 systems; not rerun here. A transposed subblock with p=k cannot be plugged into a general scalar lemma requiring k<a. |
| 7: 13≤a≤24,35≤b≤64,c≥2L−5,E>3b | UPPER35 406860f → prior real contact/record gates and 1273 auxiliary systems → actual common-record dominance + exclusion | Integer counts replayed below, not new rank replay. Use same R and the terminal endpoint of the remaining consecutive interval, not monotonicity of arbitrary contact inequalities. |

For row5 E>3b is automatic because E≥floor(ab/3)>3b on this
width range (c≤2L−6). Rows 4–7 exhaust the remaining 13≤a≤24:
first cut at b=64/65, then at c=2L−6/2L−5, and split only the upper
narrow part at b=34/35. The six counts in COUNT.log independently
come from scanning integer c and grouping by (a,b,E) within each
leaf. In particular row5 has 26,430 singleton intervals; row6 has
25,726 dimensions in 15,783 intervals; row7 has 77,642 in 53,416.
These numbers do not report H3 proof percentage.

## Row5: precise next proof unit and the shared receiver step

For a charged donor i at f=i+1, each evaluation h and its
other-velocity coordinate set J_h use the full-spark coefficient
plane W_i from the actual full-pivot kernel. The needed extra
coordinates are not abstract free middle vectors. Choose d_i
coordinate indices in J_h on which the restriction of W_i
projects invertibly. The other |J_h|−d_i coordinate classes
form a basis of C^{J_h}/W_i|_{J_h}. For each use a different
exterior ordinary label of f, with third factor the removed
third label z_ih and middle image the selected middle coordinate.
These labels are invisible in the ordinary quotient at f.
Their lifted coefficient images give these basis classes by
FIRST_GAP (4). There remain K_f e_f other exterior labels because
the charge is at most N_f−K_f e_f, so they can be selected to give
a full ordinary product basis at f. Thus the rank test of joint
coefficient-quotient surjectivity is a nonempty open on the ordinary
full-rank chart. It is not implied by the budget alone; it uses
the coefficient formula (4). Over a genuine rank chart one can
subtract original W_i kernel rows before projecting, and then
take leading divided differences of the isolated charged
coordinates. For the 2+1+1 color pattern the charged list has
10, not 12, cells and precisely 2 extra charges.

Fix one receiver g. Assign packet positions to third slots as in
the decoder. Unreserved labels may fill until exactly K_g e_g:
D_g≥X_g implies enough ordinary labels; if oversatisfied, cap the
selected independent assigned set at capacity (every slot already
has load≤K_g). At each slot a donor's mixture supports are from
the same packet and disjoint from its pure and ordinary indices;
all charged packet coordinate supports have been reserved, so
the combined in-donor list is independent. Process exterior
middle matrices in reverse cyclic order. For i with combinations
the successor has already been fixed with P_g onto on its span.
Prescribe P_{i+1}Y_i (fixing W_i); adding columns from im Y_{i+1}
moves P_gY_i freely, so every slot imposes a compatible nonempty
open on the same projected matrix. Earlier donors use only
already fixed matrices and the unchanged receiver. Pure-only
donors need no kernel conditioning. The third factors are freely
projectable per exterior label in this receiver test. Each
receiver's full rank is now a polynomial nonvanishing after
clearing chart denominators on the original raw family; combine
with the charged quotient opens **before** specializing the
same real point. Reverse the determinant limits and interpolate.

Thus one shared proof unit joins the entire PACKETS31 charged
subset (seven dimensions) through the same receiver step.
The appropriate next independently checked connection is the
literal FIRST_GAP (4) lifted-ordinary coefficient formula and
its simultaneous normalization, rather than 31 full tangent
experiments. The corresponding decoder log merely verifies
charges/deliveries/slots and was byte-matched; no changed lemma or
new arithmetic method was needed. After this small leaf, row5
is not entirely closed by this audit, because the other branches
retain their pinned geometric inputs. Row6/7 record arguments
have a different common dependency (shared marked cells and
genuine conormal) and should not be combined into a transport
module for the sake of reducing step counts.

No Lean / GitHub update. No claim of independent proof of rows
1–7 in aggregate. Count replay and PACKETS31 replay are separate
from publication or official acceptance.
