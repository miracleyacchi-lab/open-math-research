# Focused dependent-receiver raw controls

2026-12-08 JST. This package contains exactly the three requested
parameter shapes. It is a control of the actual full-tangent interface,
not a proof of the general expected-rank statement.

## Results

All fixed integer configurations passed in both prime fields, with no
rank-drop specialization and no resampling:

| b,c,t,Emax | Prime fields | Ranks for E=0,...,Emax |
|---|---|---|
| 4,4,6,0 | 1009 and 1013 | 48 |
| 5,4,6,0 | 1009 and 1013 | 60 |
| 11,11,15,6 | 1009 and 1013 | 345,348,351,354,357,360,363 |

Thus all 6 fixed-factor field systems and all 18 E-prefix checks
attain `min(3bc,t(b+c+1)+3E)`. Every prefix for a given shape uses
the same own points and the initial segment of the same probe list.

The first shape has unclipped expected corank `48-6*9=-6`; the
driver retains the actual 48-dimensional ambient bound. The second
has expected dimension exactly 60. The third has initial corank 18
and is filled by the six three-dimensional A-only probe blocks.

## Actual matrix and fixed integer recipe

For each actual own point `(a,y,z)` the new builder creates every
column in the three literal families

```
e_i tensor y tensor z,        0 <= i < 3,
a tensor b_j tensor z,        0 <= j < b,
a tensor y tensor c_k,        0 <= k < c.
```

All `3+b+c` columns per point are retained. In particular, the two
redundant tangent directions are not removed. The initial Jacobian
shapes are `48 by 66`, `60 by 72`, and `363 by 375`. The six probes
extend the last matrix to `363 by 393`. Each probe `(y,z)` contributes
the literal three columns `e_i tensor y tensor z`.

The builder uses simple coordinate products in lexicographic A,B,C
order. It uses no block decomposition, quotient calculation, normal
space, or claimed rank in constructing the matrix. Every E-prefix
is independently row-reduced from the raw vectors, rather than
inferred from the expected three-rank increment.

The common base seed is `20261208`. Per-shape seeds are the first
eight bytes of the SHA-256 of the fully recorded shape string:

| b,c,t,Emax | Coefficient seed |
|---|---:|
| 4,4,6,0 | 8039443776137954266 |
| 5,4,6,0 | 1914485275673608154 |
| 11,11,15,6 | 10987506972113170012 |

The factor recipe uses Python's `random.Random`. Each vector's first
coordinate is chosen from the nonzero integers between -9 and 9;
the remaining coordinates are integers in [-9,9]. This guarantees
nonzero factors without redrawing or observing a rank. The same
integer arrays are reduced at both primes. Every output saves the
actual arrays as well as the seed and complete recipe.

## Elimination provenance and initial environment issue

Only the NumPy-only `rref` function is reused, unchanged, from
`optimal-pooling-and-normal-charts/normal/verify.py`. Its source
file hash, exact extracted-function hash, and local file hash are
recorded in `SOURCE_MANIFEST.json`. No actual-factor builder,
normal formula, expected-corank assertion, case list, or retry loop
is copied.

The initial command attempted to use an older `numba`-dependent
elimination helper. The environment lacked `numba`, so that command
stopped at import, before generating factors or evaluating any rank.
`INITIAL_ENVIRONMENT_FAILURE.json` preserves this event and its
provenance. Switching to the retained NumPy-only helper changed no
seed or factor recipe. The successful driver needs no `numba`.

## Reproduction and artifacts

Run the complete focused control with

```bash
python3 verify.py --output /path/to/new/results
```

`results/VERIFICATION.json` is the summary. The six individual files
save actual factors, every E-prefix rank, the raw integer and modular
matrix digests, exact modular pivot coordinates, and echelon-basis
digests. Full large matrices are reproducible from the saved factors
and are not duplicated in the package.

The observed environment was Python 3.12.16 with NumPy 2.3.5.
The separately measured controls took 6.561455 seconds in total,
excluding interpreter startup and result-file writing. Replays may
differ in `elapsed_seconds` and `sum_control_seconds`; the actual
factor configurations, raw hashes, ranks, and pivot data are fixed.

No cases were added beyond the three requested shapes. All work is
outside the repository. These finite controls do not establish the
general theorem for other parameters.
