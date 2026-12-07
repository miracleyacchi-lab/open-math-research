# Reproduction and verification scope (2026-12-07 JST)

Python 3.13.5, NumPy 2.3.5. The eight executable source files in this directory were read back with Git blob hashes identical to the executed local source. Dependencies: prior assigned-priority-lane-sharing/lanes.py (f2ca4cb30775478088d748ea773b8599909a0407), check_lane.py (38e6536ad99a3f0b94f9b604b6d9a9c235329f89); assigned-reduced-core-routing/scan.py (14e8233880ab61d898b58c48775d19c80a12192e), routing.py (15da1d9341b53ba55813da1071966fa809dd285e), verify.py (f0696c0294d41d7beee28d672336217c9ac0934b). The local ZIP includes the exact dependencies and full raw logs. To reproduce in this repository:
```sh
export PYTHONPATH="../assigned-priority-lane-sharing:../assigned-reduced-core-routing:${PYTHONPATH:-}"
export OPENBLAS_NUM_THREADS=1
python -u scan_new.py 40
python -u family.py
python -u check.py
python -u mixed.py
python -u near_cube.py
python -u near_small.py
```
Local ZIP: friedland_dynamic_quota_audits_20261207.zip, 25941 bytes, 22 entries, SHA256 2c2c7da5400346c35bfbac9746d7272d8f235d5c63e093938ff68e6fe64e9c48. ZIP CRC and all 21 manifest SHA256s verified. Not committed as binary; source, theorem and summary are committed. No Lean/lake or official checker was run.

## Executed output summaries

```
COUNTS {'total': 43252, 'eligible': 41097, 'old': 10509, 'direct': 36615, 'rounded': 287, 'union': 38205, 'extra': 27696, 'extra_direct': 27415, 'extra_rounded': 281, 'perfect_extra': 284, 'perfect_extra_rounded': 187}
SCAN_REPLAY_EXACT_MATCH
FAMILY_ARITHMETIC_PASS 10000 t=4..10003
FAMILY 4 128 133 5776 288 304
FAMILY 5 200 225 15625 600 25
FAMILY 6 288 341 34596 1080 1116
FAMILY 7 392 481 67081 1764 1813
FAMILY_SMALL_SCHEDULE_PASS 12
EXHAUSTIVE_SMALL_COIN_PASS 1500
PERFECT_MIXED {'perfect': 1338, 'eligible': 1065, 'prior_dynamic': 965, 'mixed': 534, 'extra': 19}
NEAR_CUBE_ARITHMETIC_PASS 295 10000
NEAR 5 32 33 363 q2,q3 4 1
NEAR 7 44 45 675 q2,q3 6 1
NEAR 8 50 51 867 q2,q3 4 3
NEAR 11 68 69 1587 q2,q3 10 1
NEAR 100 602 603 121203 q2,q3 96 3
```

Both primes GF1009 and GF1013 independently:
- normalized simultaneous common-factor limit corank = bound for (a,m) (10,16):0, (12,15):0, (12,25):0, (14,21):0, (16,21):36, (18,40):18, (22,35):0, (26,27):12.
- All 16 actual compressed systems with explicit nonzero epsilon powers and actual slope arrays have corank 0. Three limit/actual strip retries across the suite, all first final rank trials. Full raw output in local check.log.
- Exact finite exceptions for near-cube family, verbatim stdout:

```
NEAR_SMALL 1009 t 1 a,m,r 8 9 27 matrix (48, 48) rank 48 retry 0 trial 0
NEAR_SMALL 1009 t 2 a,m,r 14 15 75 matrix (140, 140) rank 140 retry 0 trial 0
NEAR_SMALL 1009 t 3 a,m,r 20 21 147 matrix (280, 280) rank 280 retry 1 trial 0
NEAR_SMALL 1009 t 4 a,m,r 26 27 243 matrix (468, 468) rank 468 retry 1 trial 0
NEAR_SMALL 1009 t 6 a,m,r 38 39 507 matrix (988, 988) rank 988 retry 1 trial 0
NEAR_SMALL 1013 t 1 a,m,r 8 9 27 matrix (48, 48) rank 48 retry 0 trial 0
NEAR_SMALL 1013 t 2 a,m,r 14 15 75 matrix (140, 140) rank 140 retry 0 trial 0
NEAR_SMALL 1013 t 3 a,m,r 20 21 147 matrix (280, 280) rank 280 retry 0 trial 0
NEAR_SMALL 1013 t 4 a,m,r 26 27 243 matrix (468, 468) rank 468 retry 0 trial 0
NEAR_SMALL 1013 t 6 a,m,r 38 39 507 matrix (988, 988) rank 988 retry 0 trial 0
ALL_NEAR_SMALL_PASS
```

All 26 unscaled compressed rank checks are actual factor constructions, not independently randomized abstract residual entries. These are exact reductions by invertible strip solves and radial constraints; no dense original Jacobian assembled. All unbounded statements rely on the proofs, not extrapolation from arithmetic tests. Comparison counts are only against specified menus and do not represent novel literature results. Initial streaming command was unsupported before execution; normal bounded commands completed. No mathematical failure concealed.

## Local manifest SHA256

```
7c5f6d6a7d32d7661b19577b445dcce15672ae84b4eb49d8cf3b04fd6d2a4a6b  dynamic.py
f23d5eaa2b05353a03ff28c1ca2b1e7db5d4b1880c4e480f459b391e9a311961  mixed.py
b665dfcc40513c35c0801751caa8ad6c72176a7c07047a2b688d926a4e985bf4  near_cube.py
226b60a69def31f7ce9e077099ec480b5fb95ed4c54d190c6ab02a9a20f25737  near_small.py
4fb7e84f5999cc26e7063247227f3790d68618b7c2c9e80dfdc964a7e702023f  scan_new.py
c81beccdc127b25c5dde9afcc084ac4abe5bcef85abdde303edb184a03329c37  family.py
294b2ad71bcc44da86ec7b2f8a803730460aeff2bc977ee1ffe9356a31fe2a6b  check.py
9ee067d6418653392e352210d1da3b1b2f2d50e1f687cbf35e3f91ef7af65b29  actual_block.py
fb2b6696db2ce0c368ca7eeca4944cda166355620899da8f7ce0bc2832140310  scan_replay.log
046c4754df8d70c7413b83f6694efe479123c75a345a75ea9149ab3bcc8d05a6  family.log
8d2a2e948094d297acdb36f8210e060e9ab9444652b8b8e62c48f221a10ca7a7  check.log
146bd90762d5a04887750061ff144009d51707d864a3a485207c2d9ea18887d4  mixed.log
42e7819c9394d6c37501bfd09136177d0a73c64d9bd9df3b9d2d05813e842025  near_cube.log
2adfbf7a9d0837a902ed350563fe83c3077d3dab3c4838c2c7afe990e2a35d80  near_small.log
6c5d03844a4c8cd3183ef8c4badcb9f923c97ac14928196f11ca29ed19737045  REPRODUCE.md
507a1ebbac4eb82da7a0f667a426a60d80508483a317a78070ef9a2ed43be5a8  examples.json
5414b0cc0fe56f35def0ac5ceff5c166021f4ea6c8b8ae94d956cfc2839e3368  deps/check_lane.py
9dd496545adc2247b5fb541a092ff455a886facc28b0d0dfbae16d8271e424e1  deps/lanes.py
596a3fc31b331c424b53007439bac8dfe94f38e2bf5b39327fe68f82f7c526d1  deps/routing.py
f9e3acf181f3a8e901f6266138468d61128bfd175e9beb14863029483ed2ed62  deps/scan.py
273f712c0cc41fc6fd0c4486164b1ae2c74943826e915ab892191e55c8b790da  deps/verify.py
```
