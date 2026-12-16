# Replaying the checked integration
Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Use dependencies from preceding archived waves and this wave's `Near/FourRows` modules. Use the canonical cached Wave 12 three seven-row certificates; do not simultaneously import the Wave 7 unsharded seven-row certificate. The old eight-row seed is reused in `Wave14ReadyEight`. This avoids two definitions with the same name at different module paths.

Suggested order, one module at a time with `-j1 -DwarningAsError=true`:

1. `Wave14FamilyRoutes`, `Wave14NearRank`, `Wave14NearThree`, `Wave14NearCover`.
2. `Wave14ReadyEight`, `Wave14KnownShort`, `Wave14VerifiedHistory`, `Wave14ExactResidual`.
3. `Wave14EightArithmetic`, `Wave14ShortEight`, `Wave14ShortKeys`, `Wave14ShortSeedBudget`, `Wave14FinalBranches`.

The coverage integration itself was run with a 3800 MiB interpreter cap, after separation into the small modules above. Arithmetic and certificate checks have separate caps. `exact_iff_final_branches` supplies previous verified routes by named proofs. Its six fields are open proof obligations; it does not assert an inhabitant. In particular its two explicit seven-row inputs are not closed by partial GF(3) matrices.

`ShortEightRemaining` is a sufficient finite list for the whole a=8 short family with the matching and earlier checks applied. The nine named start widths are not an assertion that other constructions cannot cover them. `ShortKey` gives a finite, non-enumerating bound on candidate start obligations for each fixed first axis. Outputs or scripts that find a full rank in a finite field are separate from checking those inputs in Lean.

4. After replaying the final four-row mixed work, compile `Wave14AfterFourRows` to remove the entire a=4 first gap from the residual. `Wave14EightAfterOne` (replay the named complete GF(2) source first) removes `(8,13,15)` from the nine-entry list; this is an actual GridSpan proof. Earlier waves need not be rerun when the audited Lean source and pinned mathlib remain unchanged.

5. Replay the named `ShortSeed8_16_20FinalCached` certificate, then `Wave14EightAfterTwo` removes the second seed, including in the official-equivalence statement `exact_iff_latest`.
