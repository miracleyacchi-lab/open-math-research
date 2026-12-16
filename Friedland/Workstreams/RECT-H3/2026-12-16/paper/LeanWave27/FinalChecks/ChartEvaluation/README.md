# Exact shared-parameter rank for genuine products (Wave 27)

With the five checked Wave 27 rank and coordinate modules plus the prior H3 archive, this proves the evaluation inequality (8) for a common marked tuple algebraically independent over the parent coefficient ring and any normalized cut frames. evaluation_span_loss27 first passes the independent-list theorem to the whole space, chart_evaluation27 applies the exact shared parameter budget, and chart_kernel27 identifies that same domain and restriction with the actual productSpace of the linear forms under a common polynomial-to-function embedding. The earlier cut_frame27 supplies normalized frame existence whenever a parent basis has already been fixed; no independent-cut assumption is needed.

**Open.** These steps alone do not choose one transcendence tuple on the other geometric opens, establish the profile hypotheses, or discharge all point tests. They do not establish largeFirst, the official H3, or the official checker verdict.

**Replay.** Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Earlier dependencies: Wave26 TowerOmission26, BlockBudget26, EvalAnnihilator26, CutParameter26, CutProducts26; earlier FortyEightProducts, FortyEightBlockRank, FortyEightRowMinor, FortyEightPlaneChart, FortyEightOwnerLabels and their transitive prerequisites. With these, mathlib and this packet on LEAN_PATH, run:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3350 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
Standard axioms only. BINARY_SHA256 records local build outputs, not a portability requirement. No separate leanchecker pass is claimed.
