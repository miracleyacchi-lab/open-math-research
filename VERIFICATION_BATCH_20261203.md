# First migrated research verification batch

Six independent arithmetic candidate files (20 theorem declarations) from exact archived source blobs. The only change is wrapping each original namespace in `ResearchVerification` so the existing CI axiom audit covers its declarations. No mathematical statement, assumption or proof body is changed. Status: pending CI for this batch. A passing check certifies these arithmetic lemmas only, not the geometric or number-theoretic conjectures. The submitted Erdos reduction is archived separately and requires its pinned OMAReductions parent dependency and the official checker.

| Archived source | Original blob SHA | Active module | Theorems |
|---|---|---|---:|
| [Friedland/Lean/MarkedSeedReductionArithmetic.lean](Friedland/Lean/MarkedSeedReductionArithmetic.lean) | `f35cd58b15aace067c3b47c153089306910ef3ac` | [ResearchVerification.Friedland.MarkedSeedReductionArithmetic](ResearchVerification/Friedland/MarkedSeedReductionArithmetic.lean) | 4 |
| [Friedland/Lean/OvermarkedThreeArithmetic.lean](Friedland/Lean/OvermarkedThreeArithmetic.lean) | `053f437ac179cb50c96193483fe26d31b9ffedcc` | [ResearchVerification.Friedland.OvermarkedThreeArithmetic](ResearchVerification/Friedland/OvermarkedThreeArithmetic.lean) | 4 |
| [Erdos1052/Lean/Erdos1052AnchoredBinaryCut.lean](Erdos1052/Lean/Erdos1052AnchoredBinaryCut.lean) | `7c92b827be10ccb676a4e28b6546ba3833281053` | [ResearchVerification.Erdos1052.Erdos1052AnchoredBinaryCut](ResearchVerification/Erdos1052/Erdos1052AnchoredBinaryCut.lean) | 2 |
| [Erdos1052/Lean/Erdos1052ForestExpansionGap.lean](Erdos1052/Lean/Erdos1052ForestExpansionGap.lean) | `7ba5cb34d9d4dfa543d2764b966cdd418d22a2c9` | [ResearchVerification.Erdos1052.Erdos1052ForestExpansionGap](ResearchVerification/Erdos1052/Erdos1052ForestExpansionGap.lean) | 2 |
| [Erdos1052/Lean/Erdos1052TransferPrefix.lean](Erdos1052/Lean/Erdos1052TransferPrefix.lean) | `b3b686c61af78bcf4c338adbb0130e296fe76bdf` | [ResearchVerification.Erdos1052.Erdos1052TransferPrefix](ResearchVerification/Erdos1052/Erdos1052TransferPrefix.lean) | 2 |
| [Erdos1052/Lean/Erdos1052NoCarry.lean](Erdos1052/Lean/Erdos1052NoCarry.lean) | `727a8dbe9886a82e4c4b58910c04a81a5f6b4c9a` | [ResearchVerification.Erdos1052.Erdos1052NoCarry](ResearchVerification/Erdos1052/Erdos1052NoCarry.lean) | 6 |
