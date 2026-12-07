# Exact replay of the new disjoint-component geometric checks

2026-12-07 JST. This replay covers the new disjoint-component implementation only. It does not repeat the earlier 21 replay commands, and it does not extrapolate the finite examples to the large-axis theorem.

## Source identity

The copied sources are unchanged from commit `34cb28c2c7df8f5ec1212952f7b5f261f2d2b831`:

- `shared_actual.py`: Git blob `5310f3e0f2fe9a2d5fec90b0f9dae500c189f550`, SHA256 `6fff3cc39b44f0fda5fec63dd9e32be5227052580dd2ce5f2d29c4e7457138e8`.
- `quota.py`: blob `ed247acfc8056218a8472a6eeeb367472be47e43`, SHA256 `b0ff3d2154c9ffc707ade296ead72bf2f28b18aaad611827cc7a351b63a43fdd`.
- `literal.cpp`: blob `9f6770235870cf47d2625fb1391ee6c54fc38cde`, SHA256 `71dad17ef968dbd5164bf199731e2c6f0994d7b682bf47d748d313173998d7f8`.

The independent root verifier is copied as `independent_literal_jacobian.cpp`, SHA256 `abe585bdf652381222df8046b5e5750d406b364783186334fbfbb6a442825916`. Its already compiled identical executable was used in this replay. No binaries are included in the deliverable.

## Executed stages

1. Executed the unmodified Python source with one BLAS thread. It completed all six shared actual checks and six tied-limit checks.
2. Compared its entire stdout with the original saved log: exact byte equality, SHA256 `a33cc766ae44c3a00bf5ae3fcb0c446d1b7269522725e20155a5ac3e9b64fa75`.
3. Verified both generated literal factor files against the original expected SHA256 values; also checked headers, line counts, coordinate counts, and coefficient ranges.
4. Compiled the original `literal.cpp` and checked both factor files. Both checks succeeded; combined stdout exactly matches the original literal log.
5. Checked the same two factor files with the independent root C++ implementation. Both checks succeeded, with the same rank.

The runtime was Python 3.12.16 and NumPy 2.3.5. The original record used Python 3.13.5; despite this difference, stdout and coefficient bytes are identical.

## Exact results

| Format | s,k | Core columns including radial coordinates | Limit rank, each prime | Actual compressed rank, each prime |
|---|---|---:|---:|---:|
| 8 x 15 x 15 | 4,2 | 72 | 72 | 72 |
| 10 x 28 x 28 | 5,3 | 160 | 160 | 160 |
| 16 x 91 x 91 | 8,4 | 784 | 784 | 784 |

Primes are 1009 and 1013. There were exactly three initial singular-strip/head retries: s=5 at p=1009, and s=8 at each prime. These are the same retries as the original log. No completed final rank test failed.

Both literal factor files describe 8 x 15 x 15 at r=50. The original implementation computes the 1900 x 1800 transpose tangent matrix; the independent implementation computes columns of the 1800 x 1900 tangent matrix. All four direct checks give rank 1800.

Coefficient hashes:

```text
567880fdfffceac1cef01dc5c972db7d5d77acb9efcc35c73f4ba6923d3df0e9  literal_s4_1009.txt
5af5f8d50030a2cb7336c473ea1d1e90253ade24473c94750139b8d8fa514149  literal_s4_1013.txt
```

## Independent source/indexing review

The Python implementation retains all d-by-d radial coordinates rather than quotienting them away. Each pair therefore has 2d^2 core columns in the standard scalar basis F(1,0), F(0,1). The mixed first-factor arms insert both copies of every marked product into every pair. The tied core rows have the same generic marked Y,Z factors as the actual rows, retain precisely the component selected by the minimum exponent, and use coefficients `(1,lambda)` in this standard scalar basis.

For an active block, write scale_i=epsilon^q_i and phi'=scale_i phi, psi'=scale_i psi. With tau=theta+scale_i*kappa, the exact external pure equations become

```text
-sum(a*kappa*phi'(V)+b*kappa*psi'(U)) = -F(1,theta)(U,V),
 sum(a*phi'(V)+b*psi'(U))            = -scale_i F(0,1)(U,V).
```

These are exactly the coefficient matrix `(-rowK,row)` and `rhsA` constructed in the source. The limiting right side replaces the second row by zero, exactly `rhsL`. Thus `mapsA` holds regularized actual strips, and the final division by scale_i in the actual mixed head formula is necessary and correct.

The mixed head coefficient uses `a*(lambda-tau)` and subtracts the core-tail correction `F(1,lambda)(sum a U_i,z_l)` or its transpose counterpart. This matches the actual three-arm tangent equations. The strict exponent assertion deletes all nonowner contributions in the limit; the missing leading scalar coefficient has been normalized by its nonzero value lambda-theta. The lambda values are always different from 1 and 2.

`P[i,:,t]` and `ZH[i,:,t]` are actual head columns, consistent with their inverse-coordinate formulas. `U[i,t]`, `V[i,t]` are the actual tails of those points. The generated pure x vector is `(1,tau)` in the specified pair. The mixed x vector is `amp*(1,lambda)` in every pair, with actual long factors Y_l,Z_l in the common tail. Head offsets run through exactly W positions. The generated s=4 files contain exactly r=50 triples, with every coordinate in the expected field range.

The source fixes epsilon=11 modulo 1009 and epsilon=3 modulo 1013. Its actual slopes and amplitudes use the same epsilon and the same powers as the tied formal limit. The block offset is increased only to avoid repeated actual slopes. It does not replace the one-parameter slope pattern by independent random slopes.

Both C++ sources construct the literal three tangent arms at row coordinate `(i*m+j)*m+k`. The original uses left-to-right forward elimination; the independent source uses rightmost pivots and incremental column insertion. Products are bounded safely within the integer types at these primes. The independent source additionally checks coefficient ranges and input completeness.

## Reproduction commands

From this directory, with Python, NumPy and a C++17 compiler:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -u shared_actual.py > replay_shared_actual.log
c++ -O3 -std=c++17 literal.cpp -o literal_original
./literal_original literal_s4_1009.txt
./literal_original literal_s4_1013.txt
c++ -O3 -std=c++17 independent_literal_jacobian.cpp -o literal_independent
./literal_independent literal_s4_1009.txt
./literal_independent literal_s4_1013.txt
```

`replay_results.json` preserves the executed commands, exact stdout, return codes, hashes and runtime metadata. `source_manifest.json` records source provenance. These are finite implementation/mechanism checks; the general component transfer is proved separately in the accompanying mathematical audit.
