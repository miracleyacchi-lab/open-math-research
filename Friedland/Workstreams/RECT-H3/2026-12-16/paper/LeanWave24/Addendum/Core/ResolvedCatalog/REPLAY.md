Build using Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474, on the previous verified Wave 22/23 packages. Place prior build outputs on LEAN_PATH. Direct source pins are in INPUTS.sha256.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

SteinerCoupledStrip24 compiled with warning-as-error and passed the standard-axiom audit. Independent replay is not asserted.

SteinerCoupledCells24 compiled with warning-as-error and passed the standard-axiom audit. Independent replay is not asserted.

SteinerCoupledGrid24 passed Lean compilation with warning-as-error and the printed standard-axiom audit; independent replay is not asserted.

SteinerResolvedGate24 compiled with standard axioms (independent replay pending). It implements the all-residue, zero-surcharge gate on any checked finite catalog, in all three orientations, including rounding the third axis upward and projecting at fixed rank.
