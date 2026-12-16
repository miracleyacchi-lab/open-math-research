# Exact target alignment

- Integrated mathematical proof: `406860f29b06ae98dba887dbedf753496ea0803d`.
- Research foundations source: branch snapshot `a6a4d5f032a310daa3420020a22accb4b4d7dc91`.
- Paper Coverage and Target sources: `568b19d339574a125a0bac7fab0c48107a0b112f`. Here Target changes only its import of the shared grid theorem so the two previously duplicated BoundedGrid declarations are not imported twice.
- Official parent reduction source blob `e14cfa345c4ce68b585750a8d302e50e45d18b4e`, repository lefttosolve2/open-math-agents. OfficialH3Extract copies its exact H3 declaration into a minimal audit fixture; it is not a substitute for the actual upstream import in a submission.

Build the named ResearchVerification foundation modules, then Coverage, OfficialH3Extract, Target and ExactScopeAlignment sequentially under Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In the local scoped run, the two legacy `import Mathlib` adapters used explicit mathlib imports (see Checker notes); no Lean proof bodies in those dependencies were changed. Run `lake env leanchecker ExactScopeAlignment` against the newly compiled artifacts. The checked definitional equalities are exact for dimensions, ceiling, grid bound and quantifier order. The 13- and 20-field structures are equivalent as sufficient proof bundles through this same target; no inhabitant of either package has been constructed in this audit.
