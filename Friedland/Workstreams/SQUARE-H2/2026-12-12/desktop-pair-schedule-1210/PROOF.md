# Exact pair schedule diagnostic

Desktop Issue #2 at 2026-12-12T03:10:41Z pins aaf81d2dbd8c6b9a6cea488a2b8c3ee085f9773a. Its only reported build failure is PairScheduleLocal.lean, blob 4b048f21998137b77aa376a49c668486ac98acf8, line 47: 2*(m*m)=2*m*m. Explicit Nat.mul_assoc closes that identity after the existing distributivity and subtraction identity. No other source or theorem statement changed. Parent aaf81d2dbd8c6b9a6cea488a2b8c3ee085f9773a; Lean recheck pending. No new axiom or linter suppression.
