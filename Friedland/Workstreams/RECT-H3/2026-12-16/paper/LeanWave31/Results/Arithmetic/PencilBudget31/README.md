Standalone Lean core arithmetic, no Mathlib imports. SharpPencilCore31
bounds the ceiling slack S, the near-width condition, and rules out a
non-maximal third axis for the head budget. CompressedCore31 proves
the exact n,g,h,d,f compressed layout budget under its anonymous
natural-number hypotheses. It does not provide a genuine grid or
claim that its hypotheses hold without a separate reduction.
Both modules passed a fresh leanchecker process.

    lean -j1 -M1400 -DwarningAsError=true -o SharpPencilCore31.olean SharpPencilCore31.lean
    lean -j1 -M1400 -DwarningAsError=true -o CompressedCore31.olean CompressedCore31.lean
    LEAN_PATH=. leanchecker -v SharpPencilCore31 CompressedCore31
