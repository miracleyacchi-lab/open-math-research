# Split redistribution with four independent permutations

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use the
previous Wave 17 checked flat module path plus SplitMore (manifest SHA256
24793a942e27c1f3f6d28d52bfd4fa5859a4b35078d0f9f0cb7220d692189b2d) after
MidSplitGate. Direct imports: MidSplitTest, MidFreeTest, MidSplitGate,
MidFreeGate, MidSplitExtra. Build one at a time with
`lake env lean -M3072 -j1 -DwarningAsError=true --root=. -o NAME.olean NAME.lean`.
Order: MidSplitPermTest, MidSplitPermGate, MidSplitPermData0,
MidSplitPermData1. Use grid_list hc verified0 and grid_list hc verified1. The separate independent replay is still outstanding.

The mass tuple sums to the exact expected rank by checked finite sum. All
four permutations and both inverse laws are checked pointwise, including
full-edge fixed-point exclusion and all ten pairwise disjointness tests
per window. The split count, offset, size and auxiliary packet are then
used by the genuine five-participant simultaneous construction
`Split.permuted`; exact rank at the integer grid follows, without a
heuristic assumption about realizability of a feasible transport graph.
Shifts and equally spaced masses are not required. The natural-number
packing limits what certificates can be proposed, not the validity of the
implication. For swapped proposals, `Boundary.Matching.swap_first` and
symmetry of the expected rank recover the original statement.

In a scratch copy of replay/ run

    python3 emitter.py waveA,perm1 perm2,perm3 >new.log
    cmp new.log tally.log
    cmp MidSplitPermData0.lean ../checked/MidSplitPermData0.lean
    cmp MidSplitPermData1.lean ../checked/MidSplitPermData1.lean

Preserve the original unresolved18A for comparison before regenerating.
The named-route count includes the previous SplitMore selection; this
supplement is a subset of its exact complement. Cross-check against the
standalone census, not the number of successful solver trials. The
remaining 8 in the PACKETS31 list here mean 'not selected by these
routes', not a statement that no other proofs exist.

Solver discovery only (untrusted and optional; MILP results depend on
machine speed and SciPy’s time limit; perm2 is a prefix of 201 inputs): build seek.cpp with -O3 -std=c++17,
then run `./seek 5000 <unresolved17D`, `python3 permute.py 0 1 0 0 1
<unresolved17D`, `python3 seek2.py <unresolved17D`, and
`python3 small.py <list0`. Numerical results do not enter the Lean trust
base. The saved proposals replay deterministically without SciPy.
