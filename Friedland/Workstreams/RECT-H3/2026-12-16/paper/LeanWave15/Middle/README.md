# Spare-label cyclic stars and sparse rotated two-donor atlas

## M: theorems

All statements use the existing `RectangularH3` definitions, including the
literal complex velocity sum with the bounded factors chosen first.

* `Packet.Multi.Spare.grid_slice`: in a strict format, put r=expected a b c.
  Either b c ≤ r + floor(r/a) (b+c−2), or the same test with a and b exchanged,
  suffices for GridSpan at r. This holds in all axes, not just a=13..24.
  For m=floor(r/a), the critical ceiling forces the remainder r−am ≤ 1 whenever
  the budget passes; indeed r(a+b+c−2)−abc ≥ (r−am)(b+c−2).
  In the larger-owner regime the spare label remains in the ordinary
  exterior pool, with independent second and third raw factors on the same
  chart. The embedding extends the controls, not a fictitious rank count.
  The smaller-owner case uses the genuine matching construction.
* `Packet.Rotor.grid_rot` and `grid_probe`: proof for any accepted encoding.
  The full recipient, paired donor, and second receiving shift are all
  allowed independent cyclic offsets; the fourth point is obtained by
  inverse full rotation. Pairwise separation and every local budget are
  checked. Optional transposition is on the actual bounded-grid witness.
* `Packet.Rotor.grid_packet` proves 16 designated PACKETS31 keys via these
  alternative routes; 15 explicit keys are left out of this result.
* `Packet.Rotor.grid_frozen` includes only the indicated checked row
  shards and the 16 packet keys. Width b uses offset c−(a+b+3), length
  a+b−12 on the exact lower band. A zero plan is an omission. Repeated
  keys in other certificates, notably the earlier axis-13 atlas, must
  not be added to these counts.

## C: replay and provenance

Read the ledger and proof trace at main 568b19d339574a125a0bac7fab0c48107a0b112f,
and the fixed integrated manuscript 406860f29b06ae98dba887dbedf753496ea0803d
(PROOF/LOWER/PACKETS31/UPPER35/LOWER34/EXCEPTIONAL_COLUMNS). The four field
names follow the flat paper/Lean/Target.lean, rather than the different
PaperAssembly structure on a6a4d5f032a310daa3420020a22accb4b4d7dc91.

Compile the checked directory in modules.txt order, using the shared
verified flat imports (the prior modules themselves are unchanged):
PacketMultiUniform, UniformChoice, MatchingCovers, UniformShape,
PacketShiftTest, PacketShiftGate and their dependencies. Lean 4.33.1,
pinned mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
With LEAN_PATH pointing to the prior modules, this directory and mathlib
olean paths, run in checked:

    sha256sum -c SHA256SUMS
    while read m; do lean -j1 -M3072 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean" || exit; done < modules.txt

No external data is trusted by the Lean kernel. The following commands
reproduce the candidate generation in a *separate scratch copy* of the
replay files with Python 3 and a C++17 compiler:

    c++ -O3 -std=c++17 -o propose propose.cpp
    python3 shortlist.py >lower.todo
    ./propose 1 <lower.todo >plans1
    awk '$4==-1{print $1,$2,$3}' plans1 | ./propose 2 >plans2
    python3 generate_all.py
    ./propose 3 <pack31.in >pack31.plans
    python3 emit_packets.py
    python3 census.py

The census script reads the frozen JSON metadata plus the Lean row files.
Its counts are diagnostic, not a proof by computation of matrix rank.
`pack31.in` contains the 31 keys of the pinned packets31.json.
The executable check is `decide +kernel`, not a native decision oracle.
Compilation and #print axioms are not the official independent checker.

## O: scope excluded

No unconditional proof of any entire smallWide, smallLower, smallUpper34
or smallUpper35 field is asserted. In particular, the marked-record
dominance constructions, exceptional-column matrices, full upper
catalogues, and all remaining lower keys need further formal work.
Generated but unchecked shards are separate and not imported.
