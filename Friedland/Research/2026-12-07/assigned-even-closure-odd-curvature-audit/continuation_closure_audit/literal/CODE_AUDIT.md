# Independent audit of the literal finite certificates

2026-12-07. Scope: source review and read-only integrity checks of the original-Jacobian certificate pipeline. No additional rank searches or rank reruns were performed for this review. The arithmetic reduction and the infinite geometric theorems are outside this code-review scope.

## Conclusion

No correctness defect was found in the original Jacobian generation, GF(2)/GF(3) elimination, or saved positive factor certificates. The 22 pinned positive certificates and the four fresh small-axis certificates have the stated expected numbers of points. Their saved integer factors provide concrete characteristic-zero witnesses whenever the recorded full modular rank is certified: a maximal integer Jacobian minor nonzero modulo 2 or 3 is nonzero over the integers and hence over the complex numbers.

Reviewed local files: `replay.py`, `read_factors.cpp`, `close_small_axes.py`, and the pinned `literal.cpp` and `independent.py`. The imported even-format point-count function in `scan.py` was also inspected.

## Original Jacobian generation

All implementations use tensor coordinate index `(i*m+j)*m+k`. For a point `(x,y,z)` they generate precisely the three derivative families

- varying `x_i`: coefficients `y_j*z_k` on that fixed first coordinate;
- varying `y_j`: coefficients `x_i*z_k` on that fixed second coordinate;
- varying `z_k`: coefficients `x_i*y_j` on that fixed third coordinate.

No reduced-core rows, interpolation equations, floating-point approximations, or dimension-count substitutes occur in these rank calculations. Whether these vectors are described as Jacobian columns or transposed conormal rows does not affect rank.

The C++ point count `(a*m*m+a+2*m-3)/(a+2*m-2)` is the required ceiling. Python's `rank(a//2,m)` is equivalent because every pinned case has even `a`; that helper is not an odd-format formula. The fresh code uses the general ceiling expression directly. The stored factor headers were checked against this count.

The pinned C++ and Python generators implement the same splitmix64 recurrence, including unsigned 64-bit wraparound. Each point consumes its `a` first-factor entries, then `m` second-factor entries, then `m` third-factor entries. Python's product lists and coordinate shifts reproduce the same three derivative families. Each derivative vector has distinct coordinate indices, so constructing its bit planes with sums of powers of two introduces no carries.

Both pinned implementations may return once full ambient rank is reached. The saved files nevertheless contain all prescribed points; adding their remaining tangent columns cannot reduce that rank.

## Exact finite-field elimination

`Basis` in `literal.cpp` uses low pivots in arrays of 64-bit words. The Python implementations use high pivots in arbitrary-length integers. These are different pivot orders and storage implementations of exact elimination.

For GF(2), XOR is addition and subtraction. The second bit plane remains zero. For GF(3), the disjoint bit planes encode coefficients one and two. Negation swaps the planes. The addition formulas implement exactly the cases `1+0`, `0+1`, `2+2=1` and `2+0`, `0+2`, `1+1=2`. A pivot of coefficient two is normalized by swapping planes; elimination adds the correctly signed normalized basis vector. The tuple assignment in Python uses the old planes on both right sides. Bitwise complements cannot introduce out-of-range coordinates because every term is intersected with a bounded nonzero coefficient plane; C++ additionally rejects any padding pivot.

The integer sizes and coefficient products are safe for the reviewed dimensions and primes. The largest stored fresh case has `a*m*m=9248`, below the reader's 10000-coordinate limit.

`read_factors.cpp` reconstructs all three arms from every stored point. It checks the header, allowed prime, exact count of field-range coefficients, and absence of an additional integer token. Its `Basis` implementation is intentionally the pinned C++ implementation; independence of the successful fresh checks comes from `close_small_axes.py`'s separate high-pivot Python elimination.

The fresh generator's projectively distinct first factors and rejection of zero long factors are search choices only. The proof is determined by the explicit saved factors and their ranks, not by a genericity assertion about the sampling rule.

## File and log integrity checked

The source blobs at commit `ed3741841196fa3acf1520eb2624d465b0ca8a50` were verified against `continuation_closure_sources/SOURCES.json`, and the corresponding audit-directory copies are byte-identical. This check covered `literal.cpp`, `independent.py`, `scan.py`, `uncovered.json`, `small_cases2.txt`, and `disjoint.py`. In particular:

- `literal.cpp`: Git blob `a3adad2c293060b46e5e13591b6002fc27256a9d`;
- `independent.py`: Git blob `3617ee5e8b7d327b01e094562cbc017aafd7adc6`.

For all 22 records in `results.json`, the saved factor file's SHA256, header, expected point count, coefficient count, and field range match. The complete stored factor sequence was independently regenerated from the recorded seed for this integrity check and matches entry for entry. All three recorded stage log hashes match their actual files. The two C++ logs retain all 31 and 108 attempts, respectively; the independent Python positive log is byte-identical to the pinned source positive log.

The fresh `extra_results.json` completed during this review. It contains 11 attempts and four positive certificates, each with both a successful C++ result and an independently recorded Python full rank. Every attempt's factor hash, header, expected point count, coefficient range, and nonzero individual factors were checked. The four positive cases are:

| Format | Expected points | Verified full rank |
|---|---:|---:|
| `(4,4,4)` | 7 | 64 |
| `(4,5,5)` | 9 | 100 |
| `(8,33,33)` | 121 | 8712 |
| `(8,34,34)` | 125 | 9248 |

Failed search attempts remain in their logs and files. They are not treated as generic defects or positive certificates.

## Reproduction dependency

`replay.py` copies the pinned source files but expects a prebuilt `literal` executable; it does not compile it. `close_small_axes.py` likewise expects `read_factors` already built, with its sibling `literal.cpp` providing `Basis`. A standalone reproduction must therefore compile those exact copied sources first, for example:

```sh
g++ -O3 -std=c++17 literal.cpp -o literal
g++ -O3 -std=c++17 read_factors.cpp -o read_factors
python -u replay.py
python -u close_small_axes.py
```

The readers do not themselves establish that a header's `r` is the expected ceiling; that fact was checked separately for every stored certificate above. This is a division of responsibilities in the pipeline, not a gap in the reviewed certificate data.

This review supports the finite witnesses and their faithful reproduction. It does not replace the separate audits of the reduction from infinitely many even formats to these anchors, or establish the unresolved odd/general-rectangle parent.
