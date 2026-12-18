# Item 4 paired: basis-independent rank and first Lean seat receipt

Parent `7e00b358114004eadb892142cfedd820065c58ca`.

- The entire actual tail-combination block, before the core restriction, is the intersection of the donor kernel with the earlier-tail evaluation kernel. Lean proves that replacing its full basis preserves the physical block span. After adding the same ordinary, pure and completion rows, any onto receiver chart with the same kernel gives an equivalent full-span test. The lemma does not apply to omitted tail basis rows or a changed roster.
- A proposed normalized frame `[U;I]` passes by checking `A U+B=0` and one nonzero pivot. Its cleared frame is det(A) times the same frame, with exact kernel equality. The proof does not require computing an adjugate inside the certificate check.
- For the pinned first paired format `(15,66,118;R=593)`, the modular 27-by-27 seat matrix at receiver 0, seat 0 now has explicit accepted Lean right-inverse evidence over `ZMod 65521`, independently kernel-verified. The export matches the earlier exact hash and retains the same physical middle data, labels and slot roster. The identification of this literal seat matrix with the final symbolic template and the other seat certificates remain to be completed. This is one seat, not a receiver, a paired GridSpan, or item 4. Item 13 is untouched.

## Reproduction
Regenerate `PairedFirstExact153.json` via `PaperProofFromH3-Row4SplitAndCore/Replay/replay_first_paired.py`. Then run `python3 Replay/export_seat157.py PairedFirstExact153.json | cmp - Replay/PairedPilotSeat00157.json` and `python3 Replay/mk_pilot157.py Replay/PairedPilotSeat00157.json SplitPilotInverse157.lean`. Exporter and canonical rank builder use the same exact modular data; scripts are not Lean dependencies. The normalized-frame lemma imports the established `NearRepRawSource153.lean` from the parent chain. Adjacent logs give strict Lean and independent checker evidence; all proved results depend only on standard axioms.

[Verified raw roster, literal row readback and Grassmann graph density](../PaperProofFromH3-Row4LiteralReadback/README.md).
