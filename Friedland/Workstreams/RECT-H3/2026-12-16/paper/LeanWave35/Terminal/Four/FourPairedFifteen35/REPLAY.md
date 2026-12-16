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

## Optional external regeneration of data files

The Lean proofs use no Python oracle. To reconstruct the literal
response data and compare every generated Lean source, use Bash,
Python and NumPy (2.3.5 at generation).

    P="$PWD"; D=$(mktemp -d)
    cp paired_finite34.py split_planes34.py Paired4_12_18.json Paired4_13_26.json PairedEnd35.suffix combine35.sh "$D"
    cd "$D"
    export OPENBLAS_NUM_THREADS=1
    python3 paired_finite34.py 12 18
    python3 paired_finite34.py 13 26
    for i in 0 1 2 3; do
      python3 split_planes34.py 12 18 "$i"
      python3 split_planes34.py 13 26 "$i"
    done
    bash combine35.sh
    for m in Paired4_*Data.lean Paired4_*Plane?.lean PairFinal35.lean; do cmp "$m" "$P/$m"; done
