The character core consists of three independent modules.
- OrbitCheck28: evaluation, pure Nat/Bool, of the restricted XOR right-inverse identities for a mixed-radix residue. No claim about the soundness of the specializations is made by this module alone.
- OrbitBucket28: lift_block lifts each projected tangent block from any nontrivial ZMod p to complex surjectivity at some tuple. simultaneous_blocks uses the product-of-determinants open lemma on one common complex prototype parameter space, even when the input witnesses are different at every weight.
- OrbitFixedArm28: lift_arm interpolates a genuine velocity arm via a surjective character table; a homogeneous exceptional label contributes just one label. The Fourier and endpoint joins are separate modules.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
