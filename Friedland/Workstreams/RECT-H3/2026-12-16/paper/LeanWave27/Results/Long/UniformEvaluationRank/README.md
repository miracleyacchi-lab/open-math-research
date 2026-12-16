# Wave 27: uniform rank loss with correlated moving coefficients

This is the rank-extraction step of MIXED_GROWTH §2 (8) and FORTYEIGHT §3. The integrated paper was pinned at 406860f29b06ae98dba887dbedf753496ea0803d. The earlier lemmas are from the Wave26 archive at b620ca32733ff9acba491b58f05e70c311a63c97 (TowerOmission26, BlockBudget26, EvalAnnihilator26).

For evaluation blocks z_i whose joint coordinate tuple is algebraically independent over K, let D be any finite set of scalars in the extension field, allowed to depend on every z_i. For J many polynomials defined over K[D] and linearly independent over the extension field, the row rank of evaluation is at least min(|J|, |I| − |D|). No genericity of D and no separate field for each polynomial or for each evaluation are assumed. Choose a basis of evaluation rows. BasisShift27 shows that adjoining just its coordinates preserves independence on the complement. BasisBudget27 uses the common annihilator over the generated ring and the omitted-coordinate budget to bound the size of that complement. EvaluationLoss27 combines the two, keeping the same D and the same polynomial list.

Compile with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the above Wave26 prerequisites on LEAN_PATH. With this directory also on LEAN_PATH, run:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3050 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
Standard axioms only. BINARY_SHA256 is local build evidence, not a portability requirement. No separate kernel-only or official checker claim. This is a component theorem, not all H3.
