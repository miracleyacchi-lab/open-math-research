# One ambient space for every cut and every nonowner restriction

This module specializes the Wave 27 polynomial evaluation loss to the exact
`OutsideEvaluation` consumed by the balanced-owner exit in the archive
through cd69133e1512a4adbafcfac56635ecac9f7b588c.

- `owner_cut_loss27`: The genuine owner rows produce a basis with entries
  in their coefficient ring. Any cut in any parent therefore admits the
  identity-pivot presentation of the previous packet and the exact cost
  Σᵢ(dim Pᵢ − dim Cᵢ) dim Cᵢ.
- `actual_loss27`: Given a single jointly algebraically independent tuple
  over the base ring, adjoin all coordinates belonging to the selected
  owners. The nonowner support is an injective sublist of its complement
  in that one original tuple. Its coordinates are thus jointly independent
  over the enlarged ring. No independent coordinates are invented; cuts
  may depend on any or all marks.
- `outside_uniform27`: Replace each arbitrary plane by its intersection
  with the genuine parent. Bound each resulting dimension by Kmax and
  convert from truncated natural subtraction to the real inequality of
  the actual exit, uniformly in every column tuple and outside subset.

Additional direct dependencies: OwnerFrame27, CutFrame27, ChartEvaluation27,
FortyEightActualExit and FortyEightOwnerLabels.

**Open.** These steps alone do not choose one transcendence tuple on the other geometric opens, establish the profile hypotheses, or discharge all point tests. They do not establish largeFirst, the official H3, or the official checker verdict.

**Replay.** Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Earlier dependencies: Wave26 TowerOmission26, BlockBudget26, EvalAnnihilator26, CutParameter26, CutProducts26; earlier FortyEightProducts, FortyEightBlockRank, FortyEightRowMinor, FortyEightPlaneChart, FortyEightOwnerLabels and their transitive prerequisites. With these, mathlib and this packet on LEAN_PATH, run:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3350 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
Standard axioms only. BINARY_SHA256 records local build outputs, not a portability requirement. No separate leanchecker pass is claimed.

INPUT_SHA256 lists the resolved project-source dependency closure by module stem, excluding mathlib and the packet’s own modules. The local module names keep their wave-of-origin suffix.
