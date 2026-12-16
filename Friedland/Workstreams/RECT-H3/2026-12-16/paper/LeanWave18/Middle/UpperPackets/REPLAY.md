# Upper packet component (Wave 18)

**Scope.** This reuses the geometry of the verified MidRotorGate from Wave 15 to supply an alternative *genuine* construction for selected upper cases of LOWER34 §4 and UPPER35 §2, not by assuming a marked-record rank. It does not formalize those papers in their entirety. The exact coordinate-projection argument is in UpperPacketBridge; the literal input is a cyclic two-donor tangent packet. No incidence or dominance assumption enters the endpoint theorem.

**Lean.** Compile files in `order` on Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with earlier archived MidRotorAtlas, MidRotorGate, PlateauEndpoint and their ordinary dependencies on LEAN_PATH; use single-job lean with -DwarningAsError=true, -M3800 and the module directory as root. Fixed preceding repository snapshot: 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a. Each of seven data modules proves that all its packets pass the Boolean tests, by kernel reduction. The product and disjointness checks are the actual MidRotorGate ones. The bridge proves grid spanning also below certified endpoints when the single strict cross inequality and the cap in InInterval hold. This projects the actual tensor factors, then applies interpolation at the destination width.

**Verified theorem.** RectangularH3.Packet.Upper.grid_key requires only membership of a triple in keys. Its final conclusion is literal GridSpan at the specified expected rank. Lean also verifies that all 206 entries are distinct, admissible upper triples in the band 13≤a≤24, a≤b≤64, 2L−5≤c<(a−1)(b−1), E>3b, with 85 at b≤34 and 121 at b≥35. Explicit narrow and wide examples have no premises. No general upper statement is claimed. All reported key counts use only the endpoints; in this sample the upper interval of each hits just one triple.

**Untrusted discovery and crosscheck.** Run in replay/:
```
g++ -O2 near.cpp -o near
g++ -O2 wider.cpp -o wider
python3 upper.py >u
./near 1 <u >uz
awk '{if($3<=2*($1+$2-2)+5) print}' u >ub
./wider <ub >u2
python3 emit.py > regenerated-tally.log
cmp regenerated-tally.log tally.log
for f in UpperPacketData*.lean UpperPacketCoverage.lean; do cmp "$f" "../$f"; done
python3 audit.py > regenerated-audit.log
cmp regenerated-audit.log audit.log
```
The arithmetic audit uses the div, matching, zero and spare predicates of Wave 15; none of these 206 keys intersects those four named routes. It counts 103,368 upper E>3b triples, 103,162 outside this packet, 93,091 outside the union of the packet and those four older predicates. This is a diagnostic count, not a proof of either global coverage or disjointness against every other route. The remaining marked, concentrated-column, contact and other routes have not been discharged by this packet.
