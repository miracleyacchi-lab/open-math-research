# Verify unpaired exterior residues and third-axis projection

This four-module packet depends on the checked arbitrary Steiner geometry in Wave 22; SHA256 of its SHA256SUMS is c50692ee52ef0f78c283ae3214a9e12473d4766162bf3f50ae5b03f7f753e78f. Direct imports are pinned with INPUTS.sha256. Use Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and previously built inputs on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

The four modules compiled, printed audited standard axioms, and independently replayed. No finite rank computation is used.
