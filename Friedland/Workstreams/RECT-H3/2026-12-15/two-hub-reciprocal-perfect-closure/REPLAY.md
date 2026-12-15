# Replay

Python 3 + NumPy. From this folder:
```sh
python complement.py
python extra.py
python coverage.py
OPENBLAS_NUM_THREADS=1 python finite.py --only3
OPENBLAS_NUM_THREADS=1 python finite.py
OPENBLAS_NUM_THREADS=1 python extra_finite.py 15000
```
The first two are exact finite reductions of affine margins, not brute force truncations. coverage.py checks both logs' entire block-type coverage and analytic case classification. The two finite.py runs replay the original 37 types, and extra_finite.py replays 15 types across 7 additional shapes (no attempt to extrapolate from a failed or missing finite test). The original runs imported the unchanged G39/G41/G50 field routines; field.py extracts these same functions with standalone dependencies; a standalone first-block regression was run and passed. The h3_g57 extra test for (5,63,88) did not produce a witness; prior independently recorded actual GF(4) certificate handles it. The large (5,221,320) finite calculation was not completed, and no rank claim is made from it; the improved analytic gate handles it. The earlier exploratory third-root gates are not needed for the stated theorem and are not part of the proof.

Original-ray rank logs finite.log, finite3.log, additional successful tests extra_finite.log. Arithmetic coverage.log. Logs are not a substitute for executing the modular verification. No literal global abc-size tangent matrix was constructed in these runs; full original rank follows by the proof's normalized genuine tangent lift.
