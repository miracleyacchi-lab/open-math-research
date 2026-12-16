# Wave26 replay

Use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the prior project module outputs on LEAN_PATH and the corresponding
direct source pins in INPUTS.sha256. This repeats the checks, not the experiments.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All listed modules passed warning-as-error elaboration and standard-axiom
audit. The only independently leanchecker-replayed new modules are: SteinerHeadBudget26, MixedMinArith26, MixedOptimalArith26. No
full transitive independent kernel verification or official acceptance is asserted.
Measured memory in the logs includes resident mapped pages.
