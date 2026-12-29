# Exact certificate: the 199th secant of (P^8)^4 fills

Use n=9, r=199. Ambient affine dimension 6561, normalized tangent column count 6567. At each of the 199 explicitly determined points, each of the four factor vectors has first coordinate 1. The other 32 coordinates per point are the standard fixed unsigned SplitMix64 loop in the replay scripts, reduced mod 251 as literal nonnegative integers, seed 20261229233504. Point bytes SHA256 bd1a0f001ec53c0d63891cde036b0e5d1444c19548dde5fb4309a2a9293f5bb6. Each tangent has the radial column and all coordinate derivatives replacing one factor by each basis vector e_i for i≥1 (remaining coordinate direction is obtained using the radial column because the first entry is 1). These are literal tangent columns, in coordinate lexicographic order. No probability enters a positive rank certificate.

## Principal verification: pure integer GF(2)

Script AOP-4-Segre-9x9x9x9-r199-GF2.py, Python 3.12.16 (stdlib only), arbitrary-size integer XOR. Each input tensor coordinate is a bit, in column-major packed little-endian order. Column pivots choose the highest nonzero row and monotonically erase set bits with previously stored reduced columns. Every stored pivot certifies an increase of span dimension by one. All normalized 6567 columns evaluated with the same integer marks reduced mod 2.
~~~
columns 6567 GF2 rank 6561 columnmajor bit SHA 7aa4161e4c69a18babc47bc68403f843950e587635b68045d319b1e2eed6873e selected_columns SHA 0e88f0dcffcd6283548bf3986e218e5df2edeac39ea68e93998e8a27f4635bd0 seconds 2.672
exit=0
~~~
Positive rank over GF(2) implies a nonzero 6561-square integer minor, hence rank 6561 over C and the projective 199th secant fills. For Lean port, xor of Nat bitsets with inactive high zero strips is an exact F₂ vector-space operation, and a pivot-list collecting selected original columns is compact.

## Independent second field: GF(251)

Script AOP-4-Segre-9x9x9x9-r199-exact.py. Python 3.12.16, NumPy 2.3.5, OpenBLAS 0.3.30 USE64BITINT x86_64, 2 OpenBLAS threads. Uses the first 6561 of 6567 columns, row-major unsigned 8-bit literal minor mod 251 SHA256 fc0c11b62211fbbf61bfc4fc1cc16c8b34f753a001d47d9be14bbc21064f707f.
~~~
pivots 1024 seconds 7.191
pivots 2048 seconds 12.067
pivots 3072 seconds 14.546
pivots 4096 seconds 16.013
pivots 5120 seconds 16.65
pivots 6144 seconds 16.925
pivots 6561 seconds 16.954
RESULT 6561 det_mod_p 34 pivot_values_sha256 5baa1109dfbdbe6b66c836893ad43d69b024cdacc6865b0a48bbde72a58047e9 seconds 16.954
exit=0
~~~
The binary64 acceleration is exact here: each field residue lies in 0..250; a matrix product sums at most 64 products with magnitude ≤250² each; each computed intermediate integer is far below 2^53, hence sum/product exact. The ordinary division by 251 before floor can only round by far less than 1/251; exact integral quotients (real multiples) are representable without rounding. The residue calculation therefore agrees with Euclidean remainder. The pure integer GF(2) route needs none of these floating-point assumptions. This verifies just the specified (9,9,9,9), r=199, not arbitrary n or arbitrary formats.
