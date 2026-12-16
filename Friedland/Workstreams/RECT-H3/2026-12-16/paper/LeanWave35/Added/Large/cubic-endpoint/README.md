# Degree-three mixed endpoint

CubicEndpoint33 proves PointTest with no sampling or floating-point
bounds, scaling by a², Kmax=a, and n+1=3. The box is
p≥9/10, T≥2/3, A≤1/512, 0<ρ≤1/512, U≤6. Choosing ε=1/8 suffices.
The integer hypotheses required for this box are those in cubic_test33.
The same file proves the requisite integer bounds if c≥3L, 0<q,
3q≤a, qb≤E, q³≥a², 512M≤a, 32M≤q. For a≥1000 and 3L≤c≤8L
the choice q=floor(a/9) suffices for every 512M≤a. Application to
a common generic word and exclusion are separate lemmas.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
