# Reproduction

Lean 4.33.1, core 819816b2e0a3bf405af45ae5c7af2491d8f5bee6;
mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Restore the predecessor's unchanged verified source closure and compile in
import order. Add only the new Proof directory (Draft must not be on the
verified path). Use the command lines in README and the timing records under
Replay. Arithmetic-table generators are not trusted by the proof.

The ordered receiver data flow is:

1. cyclic third-slot labels and exact readback;
2. middle projected blocks, local rank, and lift from labels or genuine masked rows;
3. paired tagged receiver certificate on the common coordinate ring;
4. product-of-minors common-open assembly and bounded integer grid.

A separately checked numeric matrix is not a replacement for steps 2 and 3.
The catalog audit checks shape and label arithmetic only. See
Replay/catalog/README.md for its pinned input and exact replay instructions.
