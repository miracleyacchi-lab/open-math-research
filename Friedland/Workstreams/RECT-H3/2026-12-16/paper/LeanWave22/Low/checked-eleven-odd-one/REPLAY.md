# 11 rows, odd width, first short gap

The now checked seed (11,11,12;46), analytic matching at widths 13, 15 and 39, and one rank-equality check per finite endpoint prove the actual GridSpan conclusion for all odd widths in 11–19 and 39–67 at c=b+1.

The exact equivalence `eleven_odd_one_iff` reduces all remaining widths in this single parity/gap class to four literal seeds:

| Width range (odd) | Required seed width | Rank |
| --- | ---: | ---: |
| 21–25 | 21 | 98 |
| 27–37 | 27 | 130 |
| 69–213 | 69 | 359 |
| 215 and above | 215 | 1161 |

The last interval uses the width-unbounded stable lift. The four seeds remain open here. The full first-axis-11 short residual list has 57 entries after the separate exact deletion of this run's new key (11,1).

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
