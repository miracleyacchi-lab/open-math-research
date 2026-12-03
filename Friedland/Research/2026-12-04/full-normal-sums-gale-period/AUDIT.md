# Executed verification — 2026-12-04

Environment: NumPy 2.3.5, Numba 0.65.1, exact integer arithmetic modulo 1009 and 1013. No floating-point rank. The source and logs below are included verbatim. No local lean, lake or elan was available. The full geometric theorem is not yet Lean-formalized.

Reproduction:

    python -u verify.py normal
    python -u verify.py period
    python -u verify.py generic
    python -u verify.py arithmetic
    g++ -O3 -march=native -std=c++17 -shared -fPIC fastmod.cpp -o libfastmod.so
    python -u full_audit.py

- normal.log: 1,408 enlarged-group rank checks; 46 actual flexible pair-factor setups; 812 normal-sum rank comparisons. Three finite-field retries total (one at 1009, two at 1013); all declared final certificates passed. Actual V and selected N_i were independently checked against their literal pair/tangent equations.
- period.log: 11 parameter sets at each prime, 22 explicit quotient-graph constructions and 22 actual split-spectrum pair-factor witnesses; 88 truncated-period rank checks. Largest tested period length 6, largest square rank 516. All final witnesses succeeded with zero retries. The explicit quotient-graph maps do not necessarily have split spectrum in a finite field; their complex realization is proved by nonempty Zariski-open intersection. The split-spectrum witnesses independently verify actual pair factors over both primes.
- generic.log: 80 unrestricted generic pair configurations, 836 sum-rank comparisons, including h outside the new flexible range, all passed, zero retries. The proof of the h=1 and h>=b-1 extensions relies on the previously recorded paper theorems, not on these tests.
- arithmetic.log: 41,355 critical endpoint formats (4<=a<=30, a<=b<=60, 2<=h<=b-2 and c=floor(rS/d), satisfying the critical/expected-rank checks); 6,182 satisfy n<=b and the sharper E_max condition, 2,606 with nontrivial periods, 2,599 failing simple grouping of whole normals. These are counts under a specified sufficient criterion, not a new-case count, novelty claim or conjecture completion percentage. Also checked the 500 instances k=2,...,501 of the explicit unbounded family.
- full_audit.log: seven original formats at both primes, 14 actual all-r Gale systems and 168 full/tail group rank checks, zero retries. Every case fails simple whole-normal grouping. The common pair factors, scalar-pair annihilator and all normal spaces were independently constructed from their literal integer modular equations. Third factors are obtained from the kernel of the explicit full-row-rank G. Five of the seven formats at each prime were also independently checked by direct elimination of the entire reduced Gale matrix. For (6,10,32;r=42) at each prime, the original 1920-by-2016 Jacobian was eliminated and has rank 1920. Other formats use the exact Gale equivalence and per-group checks; dense original Jacobians were not eliminated for them.
- 10 exact C++/Numba RREF, pivot and nullspace cross-checks passed, including rectangular and singular matrices. The accelerated code is copied from the preceding audited path construction. An initial attempt to locate the previous helper in the universal-rectangular local directory failed because that directory contained only its transfer files; the existing modular.py from the balanced-boundary directory was used instead. No mathematical check was skipped as a result.

The paper proof is in PROOF.md, not inferred by extrapolating finite computations. The new normal-sum proof, quotient control and full-period theorem apply to arbitrary integer parameters satisfying their hypotheses. They do not establish universal multi-row Gale rank or the original full Friedland conjecture. Prior normal-line and pencil extensions are identified explicitly. No claim of official acceptance or independent novelty relative to all literature. The original target is still marked research open in the published Formal Conjectures and on Left to Solve.
