# Reproducing this continuation

Run from the extracted bundle root. The executed environment used Python
3.12.16, NumPy 2.3.5, SymPy 1.14.0, and a C++17 compiler. No network,
Lean, or GitHub access is required to replay the included finite checks.
All source factors and results are included. Do not confuse these local
replays with a Lean verification of the general geometric proofs.

## 1. Integrity before replay

```sh
python verify_manifest.py
```

This checks every listed byte count, SHA-256 and Git blob hash, and all
pinned source identities. The manifest omits itself to avoid circularity.
Replay commands rewrite result files and timing fields; retain the
original bundle if exact publication-byte comparison is wanted afterward.

## 2. Full original Jacobians and all stages

```sh
c++ -O3 -std=c++17 audit/literal_jacobian.cpp -o audit/literal_jacobian
c++ -O3 -std=c++17 odd_cont_20261207/literal_staged.cpp -o odd_cont_20261207/literal_staged
python odd_cont_20261207/verify_full.py
python odd_cont_20261207/verify_staged.py
```

Expected endings are `FULL_ODD_CRITICAL_RESULTS 18 FULL 18` and
`ALL_STAGED_CHECKS_PASS 34`. The second command uses the SAME saved old
factors and separately checks all sixteen extended-core configurations.
Its homogeneous mode sets the entire core to zero and verifies the free
strip dimension and its exact decrease after each head block.

The full verifier pivots from the right and the staged verifier from
the left. Both build the original three derivative families directly.
The derived mixed-rank field in the first result is independently
validated by the partial stage of the second run; it is not inferred
from an untested partial formula in the published data.

## 3. Actual Schur rows, local private groups, width-one border, and detector

```sh
python odd_cont_20261207/verify_schur.py
python odd_cont_20261207/arithmetic/analyze_gamma3_columns.py
python odd_cont_20261207/verify_width_one.py
python odd_cont_20261207/verify_detector.py
python odd_cont_20261207/concurrent/recheck_local_gadgets.py
```

Expected Schur ranks are `41,99,106,207` for the four saved settings.
These use the same marks and core basis in every block, and derive each
block from its literal original local equations. The global cross-head
step is the proved nonzero-commutator/common-open argument, not a claim
that a full dense matrix of width 217 was formed.

The independent gamma-three script reconstructs two blocks without
importing the source matrix-building or elimination helpers. All
156,849 column triples have a nonzero actual witness in one of those
blocks. The first block's 33 consecutive minors suffice for the torus
stack; the exact evaluation at 11 has rank 99.

Width-one replay checks ten positive projected original matrices and
two removed-point controls. Detector replay solves the actual rational
strip equations for `h=4,...,9`, setting the free `p(*)` coordinate to
zero. Its six nonzero evaluations agree with `(49-304*2^h)/11`.

The concurrent local-gadget replay builds the original local tangent
equations from actual factors; it does not use the concurrent proof's
compressed rational strip formulas to construct the matrices. The
anchor and nonanchor triples each have pure border rank 33, rank 36
after their mixed head rows, and rank 37 after appending the actual
inhomogeneous core detector column. The quadruple ranks are 44 and 48.
The expected ending is `CONCURRENT_PRIVATE_GADGETS_LITERAL_PASS 3`.
Exact matrices and detector columns are saved in
`odd_cont_20261207/concurrent/local_gadget_results.json`.

These are local rational checks. The arbitrary-dimensional simultaneous
independence argument is in
[the concurrent proof](odd_cont_20261207/concurrent/PROOF.md) and
[its independent audit](odd_cont_20261207/concurrent/AUDIT.md).
There is no dense `17 x 630 x 630` global Jacobian certificate in this
bundle; that format follows from the general theorem and exact budgets.

## 4. Arithmetic, auxiliary arms, and seed audit

```sh
python odd_cont_20261207/arithmetic/check_odd_arithmetic.py
python odd_cont_20261207/literature/check_arithmetic.py
python odd_cont_20261207/literature/check_auxiliary_literal.py
python odd_cont_20261207/literature/check_width_one_tail.py
```

The first two audit 54,684 widths and 351,134 formats, respectively.
The auxiliary literal suite has 28 exact ranks. The last script checks
the inherited 12-by-12 integer arm matrix, its two-sided inverse, and
the three tail identities symbolically.

The fixed five-slice border data include the literal factors, all
16 rows, the deleted row, and the residue of the 15-by-15 determinant
in `odd_cont_20261207/geometry/five_slice_border_gadget.json`.
For a direct check of the recorded matrix:

```sh
python - <<'PY'
import json
import sympy as s
from pathlib import Path
p = Path('odd_cont_20261207/geometry/five_slice_border_gadget.json')
d = json.loads(p.read_text())
rows = [r for i, r in enumerate(d['rows']) if i != d['deleted_row']]
assert int(s.Matrix(rows).det()) % d['prime'] == d['determinant_mod_p'] == 15
print('FIVE_SLICE_MAXIMAL_MINOR_15_MOD_101')
PY
```

The row formula from the actual factors is written explicitly in the
extended-core proof; the saved rows were independently reconstructed
from that formula before publication.

## 5. Five remaining seeds and the complete a=9 family

Replay the saved local certificates, then the cross-head conditions for
the exact same exported factors:

```sh
python odd_cont_20261207/nine_closure/verify_seeds.py --replay
python odd_cont_20261207/nine_closure/verify_cross_heads.py
audit/literal_jacobian odd_cont_20261207/nine_closure/certificates/a9_m15_h5_r55_p1009_factors.txt
```

The first command reconstructs the original marked core rows, its
kernel, all local border systems, every Schur residual, all responses,
the final stacked RREF, and the exported global factors. Expected
ending: `ALL_SAVED_SCHUR_DATA_REPLAY_PASS 5`. The five widths are
12,15,18,28,41; their core/stack ranks are 54,55,69,84,89. There are
46 local blocks. The actual kernel is used even at width 15, which
has ten marks in first dimension nine.

The second command checks all 512 ordered cross-head commutators.
The published run has `fallback_primes 0`: all are invertible modulo
1009, for the same saved factors. Thus these are full original
tangent certificates by exact block elimination at that prime, not
only generic common-open existence arguments. The last command is an
additional independent dense original-Jacobian check of the width-15
case; it must report `rows=2025`, `rank=2025`, `corank=0`.

To regenerate the five fixed-seed certificates instead of replaying:

```sh
python odd_cont_20261207/nine_closure/verify_seeds.py --prime 1009
```

The complete infinite-width conclusion for `a=9` also uses the exact
eleven-element seed list, the earlier certificates at 9,10,11,70,217,
the auxiliary-arm theorem at 21, and the proved width-two border.
The full dependency argument is in
[nine_closure/PROOF.md](odd_cont_20261207/nine_closure/PROOF.md).

## 6. What these commands do not establish

The infinite-width conclusions use the complete proofs and their pinned
dependencies, not a finite scan. The uniform `nu=1` family-span theorem
alone gives the optimal rate only when one row remains per block. The
concurrent theorem proves the optimal `tau`-row rate under
`a=2h+1`, `1<=k<=h`, `tau=4k-a>=1`, and `10k<=3a-1`:
the exact conormal dimension is `[D-tau*q]_+`, where
`D=a*h*h-k*(2a-3)`, `m=h+2q`, and `r=a*q+k`.

For its expected-rank parity tail, use
`k_*(q)=ceil(a*(h*h+q)/(4*q+2*a-3))`.
The fixed value `K=floor((3*a-1)/10)` bounds this residual when
`q>=ceil((a*h*h-K*(2*a-3))/(4*K-a))`; substituting `K` as the
residual at every later width would not in general keep `r` at the
expected count. The both-parity cubic tail remains valid independently.

Combining with width-one growth requires the additional ceiling gate
`sigma<=2*q+3*h-2*k`, where `sigma=(4*k-a)*q-D`. The exact proof in
[the transfer audit](odd_cont_20261207/arithmetic/WIDTH_ONE_TRANSFER_OF_CONCURRENT.md)
shows that, for `a=1 mod 4` and `a>=17`, the minimal residual
`k0=(a+3)/4` bridges every missing opposite-parity width before the
old grid tail. Both parities therefore start at
`h+2*ceil((a*h*h-k0*(2*a-3))/3)`, including `a=17,m>=630`.
This improved both-parity threshold remains cubic, with leading term
`a^3/6`; the quadratic bound applies to the `K`-based one-parity tail.
The saved `a=9` torus seed gives both parities from 70, and the five
additional seeds above complete all `m>=9`. The saved `a=11` width-144
Schur seed, width-two growth, the width-one bridge through odd width
439, and the odd grid at 441 give both parities from 144. The safe
family-span onset for `a=13` gives both parities from 758, using
`q>=376`, not the unproved candidate `q>=126`.
For `a=3 mod 4`, the ceiling gate can fail, so a general quadratic
both-parity theorem in that residue class is not claimed.
The remaining odd middle ranges and geometric Lean formalization are
not completed by these replays.

The saved concurrent CI record
`odd_cont_20261207/concurrent/ci_run_47820556831.json` identifies run
47820556831, job 146633659035, at commit
`119980f8765357ce8637aa2742f77c5cc31776e4`. The build/kernel/axiom step
was cancelled and the verified-commit step was skipped. This is not a
completed verification result. A separate earlier successful arithmetic
CI record does not certify the concurrent geometry.
