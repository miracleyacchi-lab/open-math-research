# A second-axis lower bound for the local word contact

Let H,M be the ranks of a genuine maximal polynomial Jacobian
word satisfying WordWindow31. For a strict triple and q with

    32a ≤ b, 9L ≤ c, q ≥ 8, 16q ≤ a,
    ab ≤ q⁴, qb ≤ E ≤ qL,

**fourth_floor35** forces b < 8M.

The fourth mixed test uses scale ab instead of a², all a owners,
depth M, and just 3H extra directions rather than the entire excess.
Under 8M≤b the required 4H selected lifts are available, the normalized
cost is ≤1/512, normalized extra count ≤1/32, and transfer budget
ratio ≤11/8. The exact mixed endpoint closes with positive strict
margin. This is a bound on a surviving genuine word, not alone a
full-span theorem.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
