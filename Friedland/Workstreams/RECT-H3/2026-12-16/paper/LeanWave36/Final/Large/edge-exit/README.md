# Degree-four floor for the short-first-axis edge

**M, Lean.** The multiplier q is independent of the flag depth K;
for the negative layer the terminal selects q=K−1. Assume strict
triples, c≥3L, b≥1024, 3a≤2b, q≥16, 4q≤a, 3ab≤4q⁴ and
qb≤E≤(q+1)L. A genuine maximal word in the verified WordWindow31
must have b<256M. The ordered degree-four test uses a 4q-label
selection (not a full-axis choice), the exact normalized rank H/ab
and scale ab. No arbitrary quotient is replaced by a generic one.

The arithmetic edge_exit36 combines the doubled falling-star cap with
the M−K thick flag under its explicitly stated bounds. It handles
the branch that lacks K+M≤b; neither ingredient alone is a universal
rank certificate. UniformTerminal36 instantiates both.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
