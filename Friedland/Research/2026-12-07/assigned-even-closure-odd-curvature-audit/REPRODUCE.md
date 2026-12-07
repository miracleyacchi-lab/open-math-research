# Reproduction and evidence boundaries

Run from the root of this directory. Python 3.10+ and a C++17 compiler are required. NumPy is needed for the shared-core replay and the root odd partial suite; the execution environment used Python 3.12.16 and NumPy 2.3.5. No local Lean executable was available. The finite closure integer and GF(2)/GF(3) suites use the Python standard library.

Run the commands on a copy if the archived logs and manifests should remain byte-identical: elapsed times may change, and several programs regenerate their factor files and logs. The initial checks below do not run rank computations.

## 1. Saved file integrity

```sh
python3 verify_manifest.py
```

`MANIFEST.json` records Git blob hashes, SHA256, sizes, and relative paths for the packaged evidence. `SOURCE_MAP.json` separately pins the supplied repository source copies. A matching hash is an integrity check, not a mathematical proof.

## 2. Complete finite anchor scan and independent certificate audit

```sh
cd continuation_closure_audit/arithmetic
python3 -u ../../continuation_closure_sources/scan.py > scan_replay.log
cd ../..
python3 -u continuation_closure_audit/arithmetic/check_certificates.py > continuation_closure_audit/arithmetic/certificate_audit.log
```

Expected counts for s=5,...,99 are 90,343 anchors: 1,427 pure, 498 shared, 88,405 asymmetric GUC, and 13 literal obligations. The independent checker reconstructs the hypotheses and local cuts of every accepted certificate, verifies every parity predecessor, and fully expands the shared schedules. Its expected certificate-stream SHA256 is `b74a66be43205af83b7c4de1ae2ed555c748e55e499a8a80ae05bb097bc2c7f7`.

The independent result reports 1,854,563 explicitly packed shared head blocks and 81,245,805 positive pair/block entries. Its reduced s=5,...,42 subset has 9,308 anchors, using the independently proved s>=43 theorem. The scripts prove exact integer sufficient conditions; the actual-factor implications are the paper proofs and geometric audits.

## 3. The 22 pinned full original-Jacobian certificates

The replay script intentionally expects a compiler-built binary from the exact source:

```sh
mkdir -p continuation_closure_audit/literal
g++ -O3 -std=c++17 continuation_closure_sources/literal.cpp -o continuation_closure_audit/literal/literal
python3 -u continuation_closure_audit/literal/replay.py
```

The original C++ search regenerates every attempt. The Python high-pivot checker independently regenerates and checks the successful factors. The final positive log must exactly match `continuation_closure_sources/independent.log`. There are 13 residual anchors, four a=6 seeds, and five a=8 seeds. This is 22 distinct positive factor configurations, each checked by both implementations, not 44 distinct formats.

The stored `factors_a*_m*_p*_seed*.txt` files have header `a m r p`, followed by r rows of x,y,z coordinates of lengths a,m,m.

## 4. Four fresh small-axis dependencies

The previous step copies the pinned `literal.cpp` into the literal directory. The reader includes its low-pivot elimination implementation; the second rank calculation uses independent high-pivot Python integer elimination on the saved factors.

```sh
g++ -O3 -std=c++17 continuation_closure_audit/literal/read_factors.cpp -o continuation_closure_audit/literal/read_factors
python3 -u continuation_closure_audit/literal/close_small_axes.py > continuation_closure_audit/literal/extra_verify.log
```

Expected successes: `(4,4,r7)` rank64, `(4,5,r9)` rank100, `(8,33,r121)` rank8712, and `(8,34,r125)` rank9248, all over GF(3). The first two have five and two preceding rejected trials respectively; the large two succeed on their first trial. All 11 attempts and their actual factor files are retained.

`read_factors` may also verify one saved GF(2) or GF(3) full certificate directly:

```sh
continuation_closure_audit/literal/read_factors continuation_closure_audit/literal/extra_a8_m34_p3_seed20261207.txt
```

## 5. Uniform arithmetic refinement and shared-core actual replay

```sh
python3 -u continuation_quota/uniform_43.py
```

Expected: 5,141 explicit exact quota certificates at s=43,...,48, including all three refined demand branches and both width-three block counts. The infinite threshold theorem is the analytic proof, not this finite run.

For the source replay of six actual shared-core systems and six normalized limits, see `continuation_shared_geometry/replay/REPRODUCE_AND_SOURCE_REVIEW.md`. That directory includes unchanged sources, exact stdout, regenerated factor files, and both full original-Jacobian implementations. The two full-factor configurations have format8×15×15, r50, and rank1800 at primes1009 and1013. Three source singular-strip retries are retained. The six normalized limits and six compressed actual checks must not be counted as twelve full original-Jacobian certificates.

## 6. Two independent odd partial-Jacobian suites

```sh
python3 -u continuation_odd/verify_partial.py > continuation_odd/verify.log
python3 -u continuation_coupled_rows/verify_odd_partial.py > continuation_coupled_rows/verify_odd_partial.log
```

Both scripts compile their own C++ verifier. The first suite has 22 repaired partial-rank checks and four zero-tail controls. The second has 30 generic checks, two canonical perturbed-tail checks, and two zero-tail controls. Every saved result matched on its first trial. These are 60 partial-rank checks in total, with two different input formats:

- The root suite header is `a m r p pure`, followed by full x,y,z rows for all points; the marks' x coordinates are read but only their first-factor arms are included.
- The second suite's header and mark rows follow its own `literal_partial.cpp`; marks contain only their y,z factors.

Do not interchange the two factor readers. The tests deliberately include positive coranks and some point counts above the critical count. They are not a proof of all odd formats. The general conclusion depends on `ODD_PARTIAL_RANK.md` and its independent geometric/arithmetic audits.

## 7. Formal status

`continuation_closure_sources/AsymmetricCoreFiniteReduction.lean` is an exact copy of the source auxiliary module. GitHub Actions run47805406070 at commit72ff305aa587f4ee0d5e2f8e88296d75cfe5ebe7 passed the repository's pinned build/kernel/axiom workflow. It verifies the signed budget identity and the abstract two-step induction along with the other imported auxiliary modules. It does not formalize the geometric premises or reflect these finite certificates. Use the repository's pinned toolchain and root verification workflow for any future Lean check.

No original-assigned theorem, official submission, or PR acceptance is claimed by these reproduction instructions.
