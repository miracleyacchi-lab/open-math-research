# Replay

Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the project outputs for the direct dependencies pinned in INPUTS.sha256.
All checked proofs retain the official rank and the grid before universal targets.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M4500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All listed modules passed warning-as-error compilation and standard axiom audits.
Independently replayed via leanchecker so far: SkolemLocal27, MixedAllGeometry27, MixedOptimal27, Wave27OptimalClosure, SteinerRounding27, SteinerUnpadded27, SkolemBreakArith27, SkolemBreak27. The reported RSS includes resident mapped pages.
