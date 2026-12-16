# Saturated star charge

For any actual maximal word on a strict triple, if K≤a, E≤K(L+1−K)
and K≤w=L−M, the quotient defect D=E−H obeys

    2D + K² ≤ 2Kw + K.

No extra rank or omitted-label premise is used. This truncates the
falling star-cost sequence because every K incident-label span already
saturates the ambient space, proved with a simultaneous open of all the
actual cross ranks. It is stronger than a triangular bound whenever
w>K+1, but is not by itself a proof of full rank.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
