# Focused actual raw differential controls for the full normal band

2026-12-08 JST. The required configuration coverage is complete. The controls
compare the actual normalized annihilator derivative with the predicted
matrix **entry by entry**. They support the interface of the separate
all-parameter paper proof; they are not its proof and do not settle the
original Friedland conjecture.

## Observed results, including the initial rank drop

The initial fixed-seed run contains exactly the requested 18 shapes, each
reduced at the two primes `1000003` and `1000033`, and the three requested
full rational solves. Every one of these 39 systems has an invertible
normalization matrix, literal product rank `t=(p+q)w-q`, the expected
normal evaluation rank `q`, and exact equality of the raw and predicted
derivatives. Of these, 37 have maximal differential rank. The remaining
two are the same rational specialization at `(w,q,p,k)=(2,2,2,3)`; its
rank is 3 instead of 4 in both fields. Both initial records remain saved.

An additional explicit coordinate construction for that one shape passes
in both fields, with rank 4. Consequently **each of the 18 required shapes
has one common rational configuration that attains maximal rank at both
primes**. There was no random resampling. Across all 41 systems, all
118,307 compared entries agree exactly. The status is deliberately
`COMPLETE_WITH_RECORDED_RANK_DROP`, not a claim that every seeded
specialization had maximal rank.

The following table reports the maximal-rank witnesses. Except for the
marked coordinate repair, these are the initial seeded configurations.

| w | q | p | k | Rank at each prime | Exact Q raw solve |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 1 | 2 | — |
| 2 | 2 | 2 | 3 | 4, coordinate repair; initial rank 3 retained | — |
| 3 | 5 | 3 | 4 | 12 | — |
| 3 | 5 | 3 | 5 | 15 | 15 |
| 3 | 5 | 3 | 6 | 15 | — |
| 3 | 5 | 4 | 6 | 18 | — |
| 3 | 5 | 4 | 7 | 20 | 20 |
| 4 | 11 | 4 | 10 | 40 | — |
| 4 | 11 | 4 | 11 | 44 | 44 |
| 4 | 11 | 4 | 12 | 44 | — |
| 5 | 17 | 5 | 17 | 85 | — |
| 5 | 18 | 5 | 18 | 90 | — |
| 5 | 19 | 5 | 19 | 95 | — |
| 6 | 28 | 3 | 14 | 84 | — |
| 6 | 29 | 3 | 14 | 84 | — |
| 6 | 29 | 3 | 15 | 87 | — |
| 4 | 12 | 4 | 20 | 48 | — |
| 4 | 10 | 4 | 1 | 4 | — |

The exact Q controls independently invert square matrices of orders 24,
27, and 60, recover their normalized kernels, solve all differentiated
equations over Q, and compute exact differential ranks 15, 20, and 44.
Their literal product ranks are 19, 22, and 49. No modular rank is used
in place of the Q rank computation.

## One rational configuration, shared by the fields

For each shape put `u=w-1`. A shape-derived fixed seed based on
`BASE_SEED=20261208` supplies integer matrices `U[j]` of size `u by k`
and coefficient vectors `v[alpha][j]` of length `u`, with entries in
`[-9,9]`. Every output saves the seed derivation, actual integer arrays,
Vandermonde nodes, and formulas below. Thus it contains the exact
rational recipe, not just a seed requiring an unspecified generator.

The shared forms are `ell_alpha=(1,s_alpha,...,s_alpha^(w-1))` at
distinct positive integer nodes. Nodes are selected once for both
primes, checking every coordinate and every coordinate sum is nonzero
in each field. No node was rejected in this run.

The actual lifts and coefficients are

```
a[j][i] = U[j][i]                 (0 <= i < u),
a[j][u] = -sum_i U[j][i],
n0 = (v[alpha][j], 0),
n = n0 - (ell_alpha.n0 / ell_alpha.ones) ones,
m[alpha][j] = ell_alpha * n       (coordinatewise).
```

The driver constructs the literal actual pairs from these data:
`e_alpha` paired with a basis of `ker ell_alpha`, and
`X_ji=g_j+sum_alpha(m[alpha][j][i]/ell_alpha[i])e_alpha` paired
with `f_i+a[j][i]`. The projected rank-one product rows are assembled
as explicit outer products and have rank `t`. This also certifies rank
`t` for the lifted actual products, since their projection is already
independent.

For the raw calculation, augment these product equations by the `q`
normalization equations at `e_alpha` and `ones`, invert that square
matrix, and recover the kernel itself from the corresponding base
right-hand sides. The recovered kernel, rather than the predicted
formula, is then used to build every differentiated right-hand side.
The full solved differential is checked back against the raw system.
Its root evaluations are compared with the independently constructed
rows `ell_alpha tensor (v[alpha][j] U[j])`.

The normalization fixes the nonzero diagonal evaluations
`F_alpha(e_beta,ones)=delta_alpha,beta ell_alpha(ones)`. Hence the
compared raw matrix is in that fixed-diagonal chart. Passing to a
unit-normalized Grassmann chart only divides each alpha's rows by
`ell_alpha(ones)` and preserves the rank. The positive sign on the
raw derivative right-hand side comes from the quotient representative
`f_i-epsilon S(a[j][i])`.

## Exact cause and repair of the observed specialization

The failed initial shape has coefficient seed `8307136269599426144` and

```
U[0] = ( 2,-1, 7),      U[1] = (-8,-9,-5),
v[0][0] = 9,           v[0][1] = 0,
v[1][0] = 3,           v[1][1] = -5,
ell[0] = (1,1),        ell[1] = (1,2).
```

The zero coefficient makes one predicted row zero, and the raw matrix
agrees with that prediction. The other three rows are independent:
the two ell vectors are independent, and the first two coordinates
of the two U vectors have determinant `-26`, nonzero in both fields.
Thus the rank is exactly 3. This is a special parameter choice, not
a failure of the generic rank statement or of the raw identity.

The additional construction uses `U[0]=(1,0,0)`, `U[1]=(0,1,0)` and
all four v coefficients equal to 1, keeping the same ell vectors.
Its four predicted rows are the tensor products of two independent
ell vectors with two independent lift directions. Their rank is
therefore 4 over Q and both prime fields; the two finite raw solves
confirm it. The initial outputs are not overwritten by these repairs.

## Reproduction and saved evidence

The complete replay command is

```bash
python3 run_controls.py --output /path/to/new/results
```

From another directory, use the absolute path to `run_controls.py`.
The wrapper runs all 39 initial controls and the two explicit repairs,
then checks that every required shape has one common passing rational
configuration at both primes. It returns zero when that coverage is
complete with precisely the documented initial rank drops.
`verify_full_band.py` alone intentionally returns nonzero on the two
initial rank drops and saves them; it is not the complete replay entry
point. The `--reuse-initial` wrapper option merely appends the explicit
repair to an existing set of 39 initial outputs.

The observed environment is Python 3.12.16, NumPy 2.3.5, and SymPy
1.14.0. The sum of separately timed numerical controls was 2.922766
seconds: 2.379454 seconds for finite-field systems and 0.543312 seconds
for the three Q systems. This excludes interpreter startup and JSON
input/output. No full initial wall time was separately captured.

`results/verification.json` retains the initial 39-control summary.
`results/overall_verification.json` records final coverage, repairs,
and all counts. Every individual result stores its complete integer
construction, coefficient seed, field or prime, exact ranks, raw
normalization checks, entry comparison count, and the equal SHA-256
digests of the independently obtained raw and predicted matrices.
Full matrices are reproduced by the code rather than duplicated in
the bundle. The digests use compact, key-sorted JSON; finite entries
are integers, and Q entries are their exact rational strings.

The two source scripts are preserved byte-for-byte in `sources/`.
`SOURCE_MANIFEST.json` records their original paths and hashes.
Only `rank` and `inverse` are imported from `sources/verify.py`;
`sources/verify_pooling.py` is the reference for the actual factors
and raw solve. The new coefficient construction and its predicted
rows are defined in `verify_full_band.py`. All edits and outputs are
confined to this independent scratch package.
