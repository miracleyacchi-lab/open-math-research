# Stable short tail from either a matching or a two-plane pencil

Let (D=a-u-2, J=a+u-2, c_0=e+u). The Lean theorem `doubled_budget_tail` assumes (4\le a\le e), (0<u), (u+2<a), (a=t+d), (3\le t),
[
  2de\le tJ,\qquad tJ+dD\le2de+4,
]
and at least one of (t,c_0) even. For every (b\ge e) with the same parity as (e), it proves the actual integer-grid spanning conclusion at the expected rank for ((a,b,b+u)). The principal theorem uses (2r=t c_0) at the seed: the budget guarantees that the expected rank is at most (r), and the positive slope plus a comparison with the bound (4) forces equality. If (t) is even the seed is a matching; otherwise it is a two-plane pencil on the even (c_0) axis. This seed is propagated by the geometric, rank-exact width-two lift. No finite records, choice of generic positions beyond the underlying checked theorems, or additional axioms are required.

The specialization `fourth_below_diagonal` takes (d=1,t=a-1,D=4). For **every** (a\ge7), all even (b\ge(a-1)(a-4)) are proved at (c=b+a-6), extending prior fixed-axis matching tails. For instance (a=10) covers (c=b+4) for even (b\ge54), and (a=12) covers (c=b+6) for even (b\ge88). This is an infinite family, not the whole rectangular H3 range.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
