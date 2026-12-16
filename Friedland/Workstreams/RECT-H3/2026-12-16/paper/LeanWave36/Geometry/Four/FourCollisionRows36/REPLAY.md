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

This package records Lean compilation and separate replay of each listed module against imports,
not a fresh complete closure or Left to Solve official checker.
Only the modules in ORDER and the precise THEOREMS.json are claimed.

## Exact regeneration, not an oracle

Run `bash cluster_regen36.sh` from this directory. It writes recovered
files only into a fresh temporary directory. The fixed point data are
`Crossed4_24_32.json`, in label order as binary integers [x,y,z,d].
The code computes all tangent columns plus the 138 ordered corrections,
finds and checks the right inverse by exact XOR, and compares regenerated
Lean source files byte for byte. No search or external program is invoked
by the proof; its rows are certified by definitional equality in Lean.
Pure binary row modules can be built with `-j1 -M980`; compile each unit
separately and sequentially. No claim about the external checker's
end-to-end memory cost is made.
