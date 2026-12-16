# Four-row replay

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Put the checked modules from the dependencies listed in RECEIPTS.json on LEAN_PATH.
The ordered per-module closures in DEPENDENCIES.json pin source hashes.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    while IFS= read -r m; do
      lean -j1 -M3350 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean"
    done < ORDER
    leanchecker -v $(cat ORDER)

This package records Lean compilation only. Local leanchecker receipts will follow separately,
not a fresh complete closure or Left to Solve official checker.
Only the modules in ORDER and the precise THEOREMS.json are claimed.

## Optional regeneration, not needed by the checker

With Python and NumPy (generated using NumPy 2.3.5), run from this
packet directory. This works in an isolated directory and compares all
regenerated certificate sources byte for byte.

    P="$PWD"; D=$(mktemp -d)
    cp paired_finite34.py split_planes34.py Paired4_10_20.json Paired4_10_20Tail34.suffix "$D"
    cd "$D"
    OPENBLAS_NUM_THREADS=1 python3 paired_finite34.py 10 20
    python3 split_planes34.py 10 20 3
    { printf 'import PairClass34\nimport OddReduction29\n'; cat Paired4_10_20Grid.lean Paired4_10_20Tail34.suffix; } > PairFirst34.lean
    for m in Paired4_10_20Data.lean Paired4_10_20Plane?.lean PairFirst34.lean; do cmp "$m" "$P/$m"; done
