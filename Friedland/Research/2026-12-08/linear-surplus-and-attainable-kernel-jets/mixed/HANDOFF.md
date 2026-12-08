# Round 4 mixed-route handoff

Assigned parent remains OPEN. No new unresolved Friedland case is claimed.
All new writes are confined to `round4/mixed/`; frozen inputs were not edited.

## New paper results

1. **One attainable tuple is enough.** In the graph closure of the actual
   generic kernel map, a single attainable limiting tuple with an
   injective actual mixed map proves existence of a genuine shared-factor
   witness. No universal quantifier over all special subplanes is needed.
2. **First source obstruction.** Every actual kernel limit lies in
   `ker C0 ∩ ker(pi C1)`. Equality follows once its dimension equals the
   known generic dimension. The raw coefficient test may be applied to
   this proved restricted source.
3. **Receiver jets.** Saturated source limits can retain directions whose
   first nonzero observation has positive order. A single invertible
   Laurent receiver transformation giving an injective regularized joint
   limit proves original nonvanishing. For a formal factor arc this proves
   existence of an actual complex factor point; numerical parameter
   specialization is asserted only for polynomial/rational factor arcs.
4. **Inactive completion.** A certified original active minor of order v
   survives arbitrary actual factor tails starting at order v+1. Generic
   such tails can simultaneously enter any proved generic-zero inactive
   kernel opens, using the same long-factor records.

## Actual symbolic controls for every even m >= 4

Split A=C^4 as two pairs. The active pair has m-2 own marks; one actual
mixed mark is retained.

| Family | Total marks | Other pair own marks | Active generic kernel | Active special kernel | Special common invisible directions |
|---|---:|---:|---:|---:|---:|
| First source jets | 2m | m+1 | 2m-4 | 3m-6 | m-2 |
| Tight receiver jets | 2m-1 | m | 2m-2 | 3m-5 | m-1 |

In the first family, the first obstruction equals the saturated source
and the ordinary limiting mixed map is injective.

In the tight family, the first obstruction has dimension 2m-1, the second
source obstruction has dimension 2m-2, and the ordinary mixed map on that
saturated limit has rank 2m-4. Two receiver rows divided by tau recover
full rank. The actual mixed determinant is

    +/- tau^2 lambda_1 lambda_2 product_i lambda_i^2.

A selected original full active augmented minor has order m in tau;
tails of order m+1 retain it. The other pair has generic kernel zero but
can have a large special kernel. All factors are shared literally.

The A=4 critical count was already closed. These families supply actual
symbolic realizations and negative controls for the new transfer
mechanism; they do not enlarge the previously closed formats.

## Executed exact checks

Command:

    OPENBLAS_NUM_THREADS=1 python -u round4/mixed/verify_attainable_jets.py

All 16 cases passed: primes 101 and 1009; m=4,6,8,10; both families.
The script verifies 48 nonzero unperturbed arc samples, 16 actual shared
higher-tail completions with fixed seeds and no retries, first/second
source obstructions, saturated bases, the tight mixed determinant and
weighted receiver rank. It also verifies the claimed monomial valuation
of a selected original augmented minor by polynomial degree bounds and
208 exact evaluation points across the 16 cases.

Each special old J_d is rejected by an explicit nonzero common invisible
vector. The tight saturated-source-only claim is rejected because the
ordinary receiver loses exactly two dimensions. These are intentional
negative controls, not failed tests.

No Lean/lake run or geometric Lean verification is claimed.

## Remaining obstruction

For arbitrary smaller odd widths, several active groups must use the
same receiver. The missing step is a common actual factor arc whose
joint regularized limiting receiver matrix is injective within the
original critical count. Separate group injections and the sum-of-
dimensions bound do not establish that relative position.

## Files

* `ATTAINABLE_KERNEL_JETS.md`: complete statements and proofs.
* `verify_attainable_jets.py`: literal exact verifier.
* `ATTAINABLE_JET_CHECKS.json`: complete machine-readable checks.
* `verify_attainable_jets.log`: executed final run.
* `SOURCE_PROVENANCE.json`: frozen input hashes and output hashes.

Root independently reviewed the counts, saturation equations, tight
mixed determinant and original minor valuation. Its formal-arc wording
correction was incorporated before this handoff.
