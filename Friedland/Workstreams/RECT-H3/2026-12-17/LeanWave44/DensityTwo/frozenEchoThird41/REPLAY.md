# Replay
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Stage all direct inputs in INPUTS.sha256 with their own exact Lean dependencies, including sibling Splice files. All names are flat.
Do not use any artifact from an earlier revision with the same basename.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3600 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done < ORDER

The reported checks in STATUS.json are for compilation only. No independent replay or official submission is claimed for this packet. Only items marked checked-compile-only have successful local receipts included.
