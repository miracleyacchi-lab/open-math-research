Use Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with checked Wave22 dependencies and the Wave23 catalog module on LEAN_PATH. The Wave23 base package SHA256SUMS digest is d283ed221bf6e274f77813e641c0709fa426ce72cd5182a778afcdfb868b44c5. Direct source pins are in INPUTS.sha256.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

SteinerProduct23 passed independent leanchecker replay.

SteinerFanoPowers23 passed Lean compilation and the printed standard-axiom audit; an independent leanchecker receipt is not present at this snapshot.

SteinerFanoGate23 passed Lean compilation and the printed standard-axiom audit; an independent leanchecker receipt is not present at this snapshot.
