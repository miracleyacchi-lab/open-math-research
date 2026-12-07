# New arbitrary-core and independent-angle verification

2026-12-07 JST. All checks use exact arithmetic modulo 1009 or 1013. No floating rank, no Lean/kernel verification, and no claim that these finite checks prove the infinite theorem.

## Executed checks

All six tests passed on their first final rank trial, with zero strip-basis retries. Each test checks the normalized limit and actual nonzero-parameter compressed system from the same heads, tails, marks, slopes, and mixed first factors. It then reconstructs all original factors and checks the full literal Jacobian using an independent C++ implementation.

| Format | h | k | r | Compressed system | Compressed rank at each prime | Original Jacobian | Original rank at each prime |
|---|---:|---:|---:|---|---:|---|---:|
| 10 x 12 x 12 | 4 | 5 | 45 | 120 x 110 | 110 | 1440 x 1530 | 1440 |
| 12 x 15 x 15 | 5 | 8 | 68 | 240 x 204 | 204 | 2700 x 2856 | 2700 |
| 20 x 20 x 20 | 8 | 18 | 138 | 960 x 920 | 920 | 8000 x 8280 | 8000 |

Every normalized limiting pair block also has full rank: 22 per pair in the first format, 34 in the second, 92 in the third. Thus all six normalized limits, all six actual compressed systems, and all six literal original Jacobians have zero corank.

The second case explicitly uses different ownership counts at the two scalar angles. All three cases have k>=s and k>h, so they test the removed minimal-core restriction and generic overmarked products.

## Actual one-parameter curves

The primitive epsilon is 11 modulo 1009 and 3 modulo 1013; multiplicative orders are checked by the prime divisors of p-1. The exact first-factor amplitudes are epsilon raised to the lower-envelope core powers p_il. In every active block the actual pure slopes are

    tau_it=theta_ib+epsilon^q_ib*(t+1).

The same kappa values 1,...,B are used in the limiting block equations. The q_ib are computed from the block and core intercepts, with one common additive offset per block. That offset is increased only to avoid duplicate actual pure slopes across blocks. Assertions verify every required strict ownership exponent inequality, q_ib>max p_il, all per-pair distinct pure slopes, and the retained marked-factor independence.

This is a test of an actual nonzero evaluation of the same one-parameter curve. It does not replace actual slopes by independent generic slope samples. Detailed powers, intercepts, assignments, and actual slopes are preserved in the six `*_curve.json` records.

## Reproduce all checks

Requirements: Python 3, NumPy, and a C++17 compiler. From this directory run:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -u validate.py
```

With no argument, the script compiles the included independent literal-Jacobian source to a local executable before running the tests. The recorded run instead reused the root audit's already compiled identical source:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -u validate.py --literal-exe ../literal_jacobian
```

The final success line is:

```text
ALL_ARBITRARY_CORE_ONE_EPS_6_LIMITS_6_ACTUAL_6_LITERAL_PASS
```

The root's original literal C++ source has SHA256 `abe585bdf652381222df8046b5e5750d406b364783186334fbfbb6a442825916`. Its local copy is identical. The unchanged generic-overmarked `verify.py` has Git blob `0cdeb9b112197267290bee7a5bb2108496ebc7ca`; `scan.py` has blob `708506973c52dea5e47715c3cfd50de5d88df9e1`. The source-matched copies and complete dependency checksums are in `deps/` and `dependencies.json`.

## Recheck a literal certificate without NumPy

Compile and run, for example:

```sh
c++ -O3 -std=c++17 deps/literal_jacobian.cpp -o literal_jacobian
./literal_jacobian variable_20_20_h8_1009.txt
```

The factor file begins with `a m r p`; each of its r remaining lines contains x (a entries), y (m entries), and z (m entries), in that order. All entries are nonnegative integers below p and below the assigned grid bound 2am^2+1. The executable constructs columns for the three literal tangent arms yz, xz, xy and computes their exact rank. It does not use the strip reduction.

All coefficient files, full rank output, compressed rank output, exponent records, and per-case summaries are included. `results.json` summarizes the six tests, and `file_manifest.json` gives content hashes. No failed final rank trial or strip retry was omitted.
