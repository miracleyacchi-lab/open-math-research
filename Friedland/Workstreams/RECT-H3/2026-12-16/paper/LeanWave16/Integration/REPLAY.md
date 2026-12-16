# Exact H3 residual integration in this tranche

Use the pinned Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 environment and the preceding verified wave dependencies by their source hashes. Compile one module at a time with warnings as errors. Keep large data files in their separate module groups instead of rebuilding old compiled sources.

1. Wave16ShortBands builds the exact finite small short branches using FirstAxis9Odd, FirstAxis10Filtered, FirstAxis11Filtered and FirstAxis12Filtered from Wave15, plus the verified Wave16EightAfterFive module. No finite witness hypothesis is asserted.
2. Wave16ExactBase constructs the exact equivalence, replacing the old short-axis seed families between first axes 9 and 12 by explicit finite lists. It leaves the whole higher-first-axis short stream and the exact previously named near/long streams visible.
3. Wave16RationalRoutes removes the actual rational-axis GridSpan family; Wave16AtlasRoutes removes the newly verified middle atlas.
4. Wave16NineLayer (when present), independently checked, makes the new finite first-axis-nine certificates usable in the low short band; the separate terminal equivalence, if present, prunes those from the target.

Numbers of atlas keys are counts of explicit selections, not counts of all official goals or proof of any excluded key. Replay of the local Lean modules is distinct from the pinned upstream static packaging preflight.
