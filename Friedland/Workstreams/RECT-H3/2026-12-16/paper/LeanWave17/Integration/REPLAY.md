# Modular integration

Use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the verified source manifests of the preceding waves. Build one module at a time with warnings as errors. Prefer loading only the needed dependency branch under a memory guard.

Wave17CoreAtlas imports the previous exact H3 residual interface and adds the checked uniform constructions, even four-row second gap, and the 82 monocolor packet cases. Wave17Compose is a parametric glue lemma: supply a separate equivalence of the old short-side interface with the desired exact shorter interface. This avoids importing the wide atlas into a local matrix check or loading all raw matrix atoms merely to check the wide-case formulas. It does not prove the remaining obligations.

Wave17ShortEight and its subsequent short module use checked endpoint theorems directly; the archive includes the originating numeric modules. Leanchecker logs are local replays against the pinned dependency closure, not official submissions.

Build the checked SlotAll, Mono and Flex dependencies before Wave17WideFinal; this exact equivalence extends Wave17CoreAtlas. Wave17ShortSeven uses the checked Seed7 dependencies and Wave17ShortEight. Wave17NineLayer uses the nine-row Wave16 declarations and the two new terminal witnesses. Each proof's axiom audit is in its module log.
