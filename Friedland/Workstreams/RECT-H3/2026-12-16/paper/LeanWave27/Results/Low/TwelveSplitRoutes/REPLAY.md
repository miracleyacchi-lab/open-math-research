# Typed AOP DAGs for 59 first-axis 12 short keys

The 732-, 1,205- and 1,814-node DAGs prove 20, 20 and 19 split derivations, respectively. Each proof is solely an application of the existing checked Route constructors. The associated geometric endpoints and roster are separate modules and must not be claimed from the raw DAGs alone.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
