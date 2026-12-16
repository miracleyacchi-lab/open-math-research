# The genuine parent chart (Wave 28 continuation of Wave 27)

Companion to the Wave 27 rank and coordinates, anchored in the H3 archive through cd69133e1512a4adbafcfac56635ecac9f7b588c. All owner matrices are functions of the one common marked tuple. A polynomial projector on the annihilator is the scalar Gram determinant times the identity minus the adjugate correction. On the nonzero-Gram locus, its kernel is contained in the row span, so the projected coordinate forms span exactly the annihilator by double duality. Extracting independent rows then gives a full list with coefficients still in the owner-generated ring, not the unmarked coordinate field. The nonzero-Gram locus is a simultaneous nonempty principal open by a separate coordinate-row witness.

**Open.** These steps alone do not choose one transcendence tuple on the other geometric opens, establish the profile hypotheses, or discharge all point tests. They do not establish largeFirst, the official H3, or the official checker verdict.

**Replay.** Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Earlier dependencies: Wave26 TowerOmission26, BlockBudget26, EvalAnnihilator26, CutParameter26, CutProducts26; earlier FortyEightProducts, FortyEightBlockRank, FortyEightRowMinor, FortyEightPlaneChart, FortyEightOwnerLabels and their transitive prerequisites. With these, mathlib and this packet on LEAN_PATH, run:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3350 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
Standard axioms only. BINARY_SHA256 records local build outputs, not a portability requirement. No separate leanchecker pass is claimed.

INPUT_SHA256 lists the resolved project-source dependency closure by module stem, excluding mathlib and the packet’s own modules. The local module names keep their wave-of-origin suffix.
