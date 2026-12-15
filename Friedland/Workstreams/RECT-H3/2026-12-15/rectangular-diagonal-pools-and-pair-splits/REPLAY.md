# Reproduction

Python 3, NumPy, SciPy; sibling G39 and G41 directories as in DEPENDENCIES.md. Scratch names h3_g39 and h3_g41 also supported.

```
sha256sum -c SHA256SUMS
python check.py
python family.py
python global_check.py
python pair.py
```

check.py uses exact GF1009 arithmetic on fixed diagonal rectangular quotient pencils realized as radial annihilators, G41 actual completed divided-difference and full-normalization routines, and residual coordinate torus transformations (including exactly recomputing full left kernels after transformations). check.log is the single-source regression plus initial pool version; pool2.log and pool3.log are successive pool-suite extensions, pool3 being current. The deterministic current pool suite is replayable separately with `python -c 'from check import test_pool; test_pool()'`. Finite retry counts are reported. A test count is not a count of independently solved formats.

family.py proves no general theorem by sampling; exact integers are checks on §3.1 and outputs candidate instances. global_check.py and pair.py compute actual normalized rank checks and then explicit original tangent maximal rank from literal factor arrays via G39 exact quotient method. Both write literal JSON owner factors, with seeds fixed. They can take several minutes. The full raw arrays are archived, so literal tangent ranks can also be replayed by loading them and invoking the imported `verify` on each entry. The arbitrary-size coordinate certificate §4.1 is mathematical, not extrapolated from 150 tests.

All exact finite computations use GF1009 except integer arithmetic. No finite sample is assumed to prove general rank, no external Lean kernel claim, no estimate of completed percentage. Old fixed-chunk comparisons refer to the specified graph with its old one-main rank budget, not all possible archived proofs.
