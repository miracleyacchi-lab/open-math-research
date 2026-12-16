# Verified arbitrary Steiner head order and projective families

Unchanged direct source imports from the earlier Wave 21 construction and PlateauEndpoint are pinned by INPUTS.sha256. Use Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with the checked Wave 21 dependency build paths on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All nine modules compiled, printed standard-axiom audits, and independently replayed. Existing earlier compiled dependencies are inputs, not claimed independently replayed by this packet. There are no computed tangent ranks in this proof. The only tiny finite computation in the projective family is the additive order-two fact for the field ZMod 2. The whole family of finite vector-space dimensions and all width/budget bounds are proved symbolically.
