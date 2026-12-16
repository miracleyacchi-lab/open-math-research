# Wave25 replay

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Put the checked modules from the dependencies listed in RECEIPTS.json on LEAN_PATH.
The ordered per-module closures in DEPENDENCIES.json pin source hashes.

    sha256sum -c SHA256SUMS
    python3 replay_ternary.py
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    while IFS= read -r m; do
      lean -j1 -M3350 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean"
    done < ORDER
    leanchecker -v "$(tail -1 ORDER)"

Local leanchecker receipts replay new declarations against checked imports,
not a fresh complete closure or Left to Solve official checker.
Only the modules in ORDER and the precise THEOREMS.json are claimed.
