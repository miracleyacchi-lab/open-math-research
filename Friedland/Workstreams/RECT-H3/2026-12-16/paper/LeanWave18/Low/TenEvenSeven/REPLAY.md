# Width-free ten-row, even second axis, gap seven

The literal 10×10×17 certificate gives 49 labels at the expected rank. Its base, words, transpose and quotient products are all kernel-checked. Membership reduction in the previous residual10 list shows the unique seed at gap seven for even second axis is this exact triple. Therefore band_10_10_17 holds for every even b≥10, not just the tested dimensions. The separate equivalence residual_10_10_17_iff removes that one entry from the full short proof obligations (42→41), without assuming the other 41. The JSON contains a numerical search witness and is not used directly as a proof.

Pinned base 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a with Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Put earlier verified dependencies and this packet on LEAN_PATH, then starting from the package root run in the ORDER listed, one module at a time:

    while read -r m; do lake env lean -M3850 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

Audit the logs for axiom sets. The receipt hashes bind exact submitted sources and logs, independent of the previous dependency hashes listed separately. This is a local Lean validation, not a full H3 verification or an official checker acceptance.
