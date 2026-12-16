The exact 10-12-18 parallel quotient certificate proves the genuine integer GridSpan theorem. The WidthFrom module checks the parity-and-gap restriction on the full residual list by kernel normalization; it then propagates the actual witness to every width in that parity class using first-tick reduction. The witness JSON is included only for diagnosis. No numerical rank result is used as a proof.

Pinned base 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a with Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Put earlier verified dependencies and this packet on LEAN_PATH, then starting from the package root run in the ORDER listed, one module at a time:

    while read -r m; do lake env lean -M3850 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

Audit the logs for axiom sets. The receipt hashes bind exact submitted sources and logs, independent of the previous dependency hashes listed separately. This is a local Lean validation, not a full H3 verification or an official checker acceptance.
