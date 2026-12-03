# Archived arithmetic candidates — batch 2

Archive commit: `01863d68a2ff2242c18584804365323a65f02c45`. All 80 recovery manifest payload Git blob IDs were checked against the repository tree; all matched. The manifest file itself is additional. This is not a claim of a complete historical inventory. The phase9 workflow is separate.

The following three Mathlib-only arithmetic candidate files are imported into the active ResearchVerification library. Only the enclosing namespace `ResearchVerification` and trailing newline normalization are added; assumptions, statements, and proof bodies are unchanged. Status: CI pending. These 16 explicitly printed declarations are not a proof of the full H2 conjecture. Historical records are not automatically promoted by copying a file.

| Archive source | Original blob SHA | Active module | Explicit audit declarations |
|---|---|---|---:|
| [Erdos1052CriticalResolution.lean](../../Erdos1052/Lean/legacy/critical-resolution/Erdos1052CriticalResolution.lean) | `f52d99edd26055e52b0766c6d7f70d092f65b4b7` | [Erdos1052CriticalResolution.lean](../../ResearchVerification/Erdos1052/Erdos1052CriticalResolution.lean) | 8 |
| [Erdos1052FrontierGap.lean](../../Erdos1052/Lean/legacy/frontier-gap/Erdos1052FrontierGap.lean) | `c3bb6a5ed136f3f333702e8b17dc8b48b0351bc2` | [Erdos1052FrontierGap.lean](../../ResearchVerification/Erdos1052/Erdos1052FrontierGap.lean) | 3 |
| [Erdos1052PeriodicAffine.lean](../../Erdos1052/Lean/legacy/periodic-affine/Erdos1052PeriodicAffine.lean) | `916071a82a5bcf6294d2b22624b3d4877cc0fd5b` | [Erdos1052PeriodicAffine.lean](../../ResearchVerification/Erdos1052/Erdos1052PeriodicAffine.lean) | 5 |

Four other recovered legacy files are not activated: two odd/even-five modules and the Friedland submitted reduction require pinned OMAReductions parent dependencies, and SevenSquareFamilyClosure is an extracted source fragment requiring the original private definitions. Do not weaken or stub those dependencies. The three still-missing Friedland archive sources are SevenSquareSeedLink, SevenSquareCrossStandalone, and GaleTwoRowRounding.
