# General closed-interval plateau theorem

For fixed first axis and short gap, the critical-rank increase over a two-width step is at most the first axis. `rank_from_endpoints` proves that if an entire even-width-step interval attains this rate, each intervening step also attains it. The argument sandwiches the intermediate rank between the step bounds from the two endpoints.

`grid_on_closed_plateau` then constructs the genuine grid conclusion at every width in that interval using the existing G59 width-two lift. Its premises are a single genuine endpoint seed, the short-gap condition, a natural rank equality at the upper endpoint, and dimension/parity bounds. It does not require numerical rank checks at each width, arbitrary general-position assertions, or the minimum-slope assumption of the open-ended tail theorem.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
