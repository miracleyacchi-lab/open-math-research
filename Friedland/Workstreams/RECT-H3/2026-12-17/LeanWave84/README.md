# RECT-H3: remaining field audit and actual Gale coordinate bridge

Local Lean 4.33.1 compilation and compiler axiom audit; pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one guarded compiler process at a time (-M3350 -j1 -DwarningAsError=true). Build against the previous verified branch. Compile PaperGaleFlatten84 and PaperGaleMaxRank84 before PaperGaleCoordinateRank84. Some Hall imports use the existing pinned Hall overlay. Read [REMAINING.md](REMAINING.md) for the 13-field coverage gates and six assigned lanes; FIELD_AUDIT.log records the source-level audit.

- `PaperGaleAmbient84`: For the actual fixed label subspaces, coefficient variations span all supported right-hand sides. If each coefficient variation has a genuine kernel derivative, every supported right-hand side lies in the genuine Gale range.
- `PaperGaleMaxRank84`: A globally maximal rank exists with the pair-mark label spaces fixed. No affine coefficient variation exceeds it.
- `PaperGaleFlatten84`: The literal block-column matrix agrees with the genuine fixed-mark Gale operator in chosen bases and has the correct affine jets.
- `PaperGaleCoordinateRank84`: The actual block-column matrix has exactly the rank of the original fixed-mark Gale map; a maximal coefficient matrix works in these coordinates too.
- `PaperAffineGaleJet84`: On the chosen invertible pivot of an affine coefficient variation, a global rank bound entails both top and remaining genuine differentiated equations.
- `CenteredBlockSpan84`: Rows supported on each receiver block span the joint image if their actual local projections are onto.
- `OuterNearReceiverProbe58`: Construct common owner and quotient pivot probes from independence and surjectivity on the actual annihilator.
- `WideOldPoly84`: The left-endpoint old polynomial family evaluates to the literal owner-plus-bridge columns, with the proven old rank bound.

The central outstanding SIX step is to choose and reindex an actual nonzero maximal-rank pivot in the flattened Gale matrix so the affine block derivative applies to every coefficient perturbation, then use the verified range bridge and prove the moving support lower bound. No new complete PaperInputs field or full H3 proof is claimed.
