# Three ten-row critical tangent witnesses

**C.** Apply BAND.md §§1–3 without modification to these exact parameters in ten.txt. The resulting ten.log data have the following meanings.

| $a$ | $b$ | $c$ | $E$ | Seed | Padding | Largest live input dimension | Verified conormal columns |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 65 | 116 | 251 | 1 | 57 | 309 | 20,648 |
| 10 | 67 | 119 | 259 | 1 | 59 | 319 | 21,896 |
| 10 | 68 | 122 | 261 | 3 | 153 | 413 | 22,570 |

For each row the terminal nullity is zero over $\mathbf F_{1009}$, proving full genuine critical tangent rank and, by the nonzero minor and interpolation argument, the bounded integer witness. The total number of verified conormal columns is 65,114. The single-core run took 3.525 seconds, a machine-dependent observation.

~~~sh
g++ -std=c++17 -O3 -march=native quick.cpp -o quick
./quick < ten.txt > ten.check
cmp ten.log ten.check
~~~

These witnesses refer only to the listed triples; no numerical extrapolation is used.

