# Three-dimensional pencil with seven heads

This packet depends on the independently replayed Wave 21 heterogeneous glue (digest of its SHA256SUMS: 05dd47b75842ff13440028c75b31c2a269fdbbf13bcec4e00120dad89392b99b) and the Wave 20 Wide gate. Direct unchanged source inputs are pinned by INPUTS.sha256. Run in the same Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474 environment, placing previously built dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All six new modules compiled with warnings as errors, printed audits with only the standard three axioms or subsets, and had a successful independent leanchecker replay. Fano pair incidence and the three-way head partition are checked by kernel computation on fixed sets of sizes at most seven. No matrix rank is established by finite experiments; exterior widths, number of planes, and all synthesis of the actual tangent configuration are symbolic. No claim of a full H3 or external checker pass.
