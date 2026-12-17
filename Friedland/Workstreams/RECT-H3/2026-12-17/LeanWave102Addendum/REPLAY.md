# Replay

Use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`;
use `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`
and `leanchecker -v MODULE`. First verify `sha256sum -c SHA256SUMS`.

- **Finite**: the 29 original sources are all in the tracked directory
  `Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave39/Short/short-two-actual39/`
  at commit `e793db9994df1f3a5f4ac3e7e079fa24023b20b2`. See the precise
  blob IDs and SHA256 in `Finite/pinned-dependencies.tsv`. Follow that
  directory's ORDER and EXTERNAL imports (or build the transitive
  closure of the new files). In the same Lean module search root,
  build ThirdFiniteRoutes102, ThirdFiniteRoutesAudit102,
  ThirdFiniteGrid102, ThirdFiniteCritical102 in that order. The two
  files under PortableChecks are optional patches individually
  compiled with `decide +kernel` replacing the internal custom
  elaborator. They are not an official checker certificate.
- **Word**: build Wave101 and Wave102 dependencies, then
  ThirdFourSmallThreshold102, ThirdFourWord102, ThirdFourActualDelivery102, ThirdFourFiniteDelivery102 and ThirdFourAllReceiverCapacity102.
- **Pointwise**: run `python3 generate.py` from Pointwise. The script
  generates the complete proposed chunk source, not evidence that all
  chunks compiled. Build ThirdPointwiseMaskChecker102, then the selected
  CheckedSamples. ThirdPointwiseMaskSound102 also imports the Wave101
  original ceiling-rank adapter. Check the printed axiom lists.
