# Unique Crystal Components

Research ledger for Arxiv.1601.03081.crystals_components_unique. Main goal: unconditional uniqueness for every odd crystal, or a valid counterexample. Current status: OPEN. Focus: R3.H3 and R1.H2.R2.H2. No complete proof or formal verification is claimed.

- [2026-12-17 proof notes](Research/2026-12-17/PROOF.md): baseline, prior-work audit, arbitrary-gap identities, finite-field obstruction, cyclotomic gcd/resultant bound, and limits of local methods.
- [Reproducible exact checks](Research/2026-12-17/verify.py): Python 3, no dependencies. Finite diagnostics only.
- [2026-12-17 polynomial and gcd notes](Research/2026-12-17-bilu-tichy-gcd/PROOF.md): indecomposability, fixed-index finiteness, exact strong divisibility, and unrestricted resultant bound; [checks](Research/2026-12-17-bilu-tichy-gcd/verify.py).
- [2026-12-17 effective degree bounds](Research/2026-12-17-effective-degree/PROOF.md): exact root denominators, explicit bounds for all noncoprime degree pairs, and six fully checked pairs; [checks](Research/2026-12-17-effective-degree/verify.py).
- [2026-12-17 genus and irreducibility](Research/2026-12-17-2adic-genus/PROOF.md): simultaneous 2-adic rescaling, absolute irreducibility, explicit geometric genus lower bounds, and rational-point finiteness for all fixed index pairs; [checks](Research/2026-12-17-2adic-genus/verify.py).
- [2026-12-17 real roots and monodromy](Research/2026-12-17-real-monodromy/PROOF.md): absolute indecomposability, symmetric monodromy, genus and gonality bounds; [checks](Research/2026-12-17-real-monodromy/verify.py).
- [2026-12-17 reduced quotient bounds](Research/2026-12-17-reduced-quotient/PROOF.md): effective finite algorithm for any reduced quotient numerator bound, arbitrary indices and parameters; [checks](Research/2026-12-17-reduced-quotient/verify.py).
- [2026-12-17 reduced gap and factor transport](Research/2026-12-17-gap-transport/PROOF.md): effective bounded-gap algorithm, cubic prime-power exclusion and parameter transport; [checks](Research/2026-12-17-gap-transport/verify.py).
- [2026-12-17 transport matrix and common-quotient bounds](Research/2026-12-17-transport-matrix/PROOF.md): exact transport, bounded E and D, prime-quotient exclusion; [E check](Research/2026-12-17-transport-matrix/verify.py), [D check](Research/2026-12-17-transport-matrix/check_D.py).

- [Common real-quadratic unit rigidity](Research/2026-12-17-common-unit-rigidity/PROOF.md): unconditional exclusion of equal real quadratic fields.
- [Uniform index and parameter-gap bounds](Research/2026-12-17-uniform-index-gap/PROOF.md): explicit polylogarithmic index cap for q>=5, near-diagonal finiteness, effective q=4 bound.

- [Parameter gcd and reduced-ratio bounds](Research/2026-12-17-parameter-gcd/PROOF.md): universal gcd congruences, effective reduced-ratio finiteness, and residual-gap lower bound; [checks](Research/2026-12-17-parameter-gcd/verify.py).

- [Elementary four-block gap and sum-gcd bounds](Research/2026-12-17-cross-gap/PROOF.md): arbitrary-index bounds for either cross-gap, exact exclusion of both gaps through 60 and sum-gcd through 2000; [gap check](Research/2026-12-17-cross-gap/verify.py), [sum-gcd check](Research/2026-12-17-cross-gap/verify_sum_gcd.py).

- [Prime-power square lifts and bounded common recurrence gcd](Research/2026-12-17-square-lift-H/PROOF.md): exact gap factorization, effective bounds for i>=3 and complete H<=2 exclusion, cubic transport and bounded-H finiteness; [scan](Research/2026-12-17-square-lift-H/scan_H.py), [diagnostics](Research/2026-12-17-square-lift-H/check.py), [cubic diagnostics](Research/2026-12-17-square-lift-H/check_cubic.py).

- [Odd-prime support: three excluded, four finite](Research/2026-12-17-prime-support-four/PROOF.md): complete exclusion for at most three distinct odd primes of n+1, exact Lehmer power-of-two classification, general prime valuation constraints, four-prime finiteness; [executed exact checks](Research/2026-12-17-prime-support-four/verify.py). The earlier at-least-three bound is already known upstream.

- [Four-prime index refinement](Research/2026-12-17-four-prime-small-indices/PROOF.md): elementary even-factor lemma, high-index uniqueness, reduction to three fixed polynomial pairs and two q=4 branches; [executed verification](Research/2026-12-17-four-prime-small-indices/verify.py).

- [Prime-power complement bounds](Research/2026-12-17-prime-power-complement/PROOF.md): arbitrary-index effective bound for the complement of a full prime power in the larger cofactor (and smaller one for q=4), exact exclusion through 50, elimination of four-prime index-three branches and additional index-four restrictions; [executed scan](Research/2026-12-17-prime-power-complement/verify.py), [small rows](Research/2026-12-17-prime-power-complement/check_small.py).

- [Two-sided uniform prime-power complement bound](Research/2026-12-17-smaller-complement-uniform/PROOF.md): arbitrary-parameter polynomial bound on n+1 in either cofactor complement, complete smaller-complement exclusion through 9, exact unrestricted quadratic reformulation; [executed verification](Research/2026-12-17-smaller-complement-uniform/verify.py). The M=11 run was incomplete.

- [Four-prime complete exclusion and cross-transport bounds](Research/2026-12-17-four-prime-complete/PROOF.md): paper proof excluding all collisions with at most four distinct odd primes in n+1, using the earlier paper reductions and independently rerun finite dependencies; arbitrary-index cross-transport identities and effective bounds for i>=3. [Executed verification](Research/2026-12-17-four-prime-complete/verify.py). No Lean certification or full conjecture proof.

- [Exact cross-gcd determinant and transfer bounds](Research/2026-12-17-transfer-determinant/PROOF.md): unrestricted determinant and gcd normalization, improved polynomial bounds, complete A<=11 exclusion for i>=3 and product<=201 exclusion for all indices; [actual execution log](Research/2026-12-17-transfer-determinant/run.log). No full proof or Lean certification.

- [Cross-discriminant square-class exclusions](Research/2026-12-17-cross-discriminant-exclusion/PROOF.md): unconditional exclusion of q(p-4) square and p(q-4) square (latter for q>=5), arbitrary indices and prime support, integer-gap argument and complete finite cubic checks; [code](Research/2026-12-17-cross-discriminant-exclusion/verify.py), [actual log](Research/2026-12-17-cross-discriminant-exclusion/run.log). Not a complete conjecture proof or Lean certification.

- [Shifted square-class tensor determinant](Research/2026-12-17-shift-squareclass-norm/PROOF.md): cross-research audit, integer Kronecker determinant, bound N<11664*p^12*q^9/d^8 when (p-4)(q-4) is square, exact exclusion of i>=11 in that branch; [index caps for 7<=i<=10](Research/2026-12-17-shift-squareclass-norm/ADDENDUM.md), [executed verification](Research/2026-12-17-shift-squareclass-norm/verify.py), [log](Research/2026-12-17-shift-squareclass-norm/run.log). No full proof, direct arithmetic-tensor comparison application or Lean certification.

- [Second cancellation and mixed-gcd constraints](Research/2026-12-17-second-cancellation/PROOF.md): dependent shifted-square-class lower bound p>d*q^2/25, exact exclusion of all i>=9 and of i>=4,p<=1000q, general mixed parameter gcd constraints; [verification](Research/2026-12-17-second-cancellation/verify.py), [ratio scan](Research/2026-12-17-second-cancellation/scan_ratio.py), [log](Research/2026-12-17-second-cancellation/run.log), [ratio log](Research/2026-12-17-second-cancellation/ratio.log). Not a full proof or Lean certification.

- [Complete shifted-dependent square-class exclusion](Research/2026-12-17-shift-squareclass-complete/PROOF.md): independent recertification of the norm bound, exact Lucas polynomial-part identity and lattice obstruction; complete exclusion of all p>q>=5 with (p-4)(q-4) square, including small indices; [executed verification](Research/2026-12-17-shift-squareclass-complete/verify.py), [actual log](Research/2026-12-17-shift-squareclass-complete/run.log). Independent classes and q=4 remain open. Not Lean certified.

- [Fixed-field finiteness, square gaps and parabolic index bounds](Research/2026-12-17-fixed-fields-parabolic/PROOF.md): uniform finite collision count per pair of distinct quadratic fields via nondegenerate S-unit blocks and Laurent-polynomial kernel exclusion; universal square-gap theorem; explicit polynomial cap on i for N_i(p)+1 square; complete q=4,p<=1000 exclusion by exact Pell seed and rational-log reduction; [actual execution summary](Research/2026-12-17-fixed-fields-parabolic/RUN-SUMMARY.txt). Full code and logs in conversation archive crystal-fixed-fields-20261217.zip. No global proof or Lean certification.

- [Fixed generation-field square-class finiteness](Research/2026-12-18-fixed-field-subspace/PROOF.md): Schmidt Subspace Theorem proof for fixed generation field and squarefree part of n+2, including q=4; independently rerun complete parabolic exclusion through p=5000 with per-parameter exact cap; full code and actual logs in conversation archive crystal-subspace-20261218.zip. No global proof, Lean certification, or absolute Subspace Theorem application to varying fields.

- [quadratic-character-transport](Research/2026-12-18-quadratic-character-transport/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [cross-resultant-bound](Research/2026-12-18-cross-resultant-bound/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [resultant-period-refinement](Research/2026-12-18-resultant-period-refinement/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [adjacent-resultants](Research/2026-12-18-adjacent-resultants/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [central-factor](Research/2026-12-18-central-factor/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [residual-2adic](Research/2026-12-18-residual-2adic/PROOF.md): partial continuation notes; see consolidated audit for limitations.
- [consolidated-audit](Research/2026-12-18-consolidated-audit/PROOF.md): partial continuation notes; see consolidated audit for limitations.

Keep subsequent notes in uniquely dated packages, preserve sources, distinguish paper proof from Lean/checker acceptance, and never treat finite searches as a general proof.
