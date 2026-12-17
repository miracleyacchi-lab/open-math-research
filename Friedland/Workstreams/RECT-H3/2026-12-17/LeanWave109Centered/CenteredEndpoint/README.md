# Tight paired CENTERED endpoint now Lean-verified

Theorem: RectangularH3.Centered.Tight.centered_25_25_89
(CenteredTightFinal146.lean) proves GridSpan 25 25 89 (expected 25 25 89).
It uses the exact critical rank 407 and the original official grid of
111251 available values per coordinate, fixed before the universal
target tensor. No separate generic-rank paraphrase is used.

This is a real tight case of the original paired CENTERED route,
with L=48, E=218, shift 41, min K=max d=8. The encoded original slot
book is preserved. Lean checks all 25 receiving blocks' arithmetic,
and the symbolic erasure theorem matches the checks to the corresponding
typed bank. The prior geometric conversion supplies the actual shared
configuration and true tangent full rank. There is no finite-field
rank test, native decision, additional axiom, or unproved matrix
surjectivity in this theorem.

A previous large typed arithmetic run exceeded the 3,350 MB cap.
Instead we proved a one-pass tally, separated the Nat-only checker
from mathematical imports, and made independent receiver declarations
with bounded memory. The five groups are not five simultaneous builds.
No original Lean verification was discarded or altered. All seven
modules in ORDER compiled in strict mode and passed leanchecker -v.
The numerical groups depend on propext only; the final theorem uses
only propext, Classical.choice, Quot.sound. Reader may consult individual
peak RSS and wall measurements per stage in logs/ or VERIFICATION.json.
This is not a professional submission resource estimate or check.

## Incremental replay

Use Lean 4.33.1 and the matching Mathlib Git tree at
0df444a360eaa60ab8c11dca51a86af692955474, as in the 107 receipt.
Place the verified older CENTERED modules 115–126, 127–135, 137–138,
and 141 in H3CENTERED (or place this turn's prerequisite objects in
local obj/). H3BASE is the flat foundational module directory from
the earlier receipt. Set H3ROOT to the directory containing lean/ and
mathlib/ and replay in a scratch copy:

    sha256sum -c SHA256SUMS
    while IFS= read -r m; do bash run.sh "$m" || exit 1; done < ORDER

Prerequisite source hashes are recorded in VERIFICATION.json.
Use the prior 142 receipt's instructions to check the Python generator
provenance against its exact pinned repository source. The generator's
claims are not trusted by the Lean proof.

## Remaining

The theorem closes exactly (a,b,c)=(25,25,89). The existing generic
constructors certify any finite valid reverse-ordered slot book; this
does not prove that all such books exist. The next meaningful step is
to prove a parameterized compressed decoder or interval/roster theorem
for the whole paired complement, not to rerun finite tangent-matrix
checks or compile each individual donor mask. The canonical and
quadratic branches of CENTERED also require their separate coverage
and formal integration. PaperInputs.centered and the official H3 for
all dimensions have not been claimed. No submission was made.
