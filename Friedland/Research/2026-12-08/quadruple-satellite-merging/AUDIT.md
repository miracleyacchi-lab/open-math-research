# Verification record
2026-12-08 JST. Start main 34e795352edac1e2f38aac5f305276fbaf10ff2f; ledger ad3455f4d5a42025fe22f900d5b7d316cdd64f75. Source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb; RESEARCH_WORKFLOW 31654a76c02d8d9d5108cc31f32268eb530e61c2. Start main push CI 47890199943 completed success, not geometric proof of all archived results.
Commands:
- python -c 'from verify import main; main()' -> SUCCESS 130 of 130 retries 4 (GF101,1009; 40 jet,25 cross templates per field).
- python undermark.py -> SUCCESS 80 of 80 retries 1 (40 fixed types each).
- python independent.py -> SUCCESS 38 of 38 retries 0 (GF1009,1013; actual original factors, nonzero epsilon, descending-pivot elimination). Four-slice tests include all evaluation prefixes, variable d=5..10 tests only E=0.
- python scan.py -> 23312 cases a=9..101 odd, a<=m<=10a, 32 large-width controls; lower k11497 max decrease24; raw bound improved14693, raw zero1344->1739, sum57191028->39192484; G-rounded improved14635, zero1400->1801. Counts compare specified optimized 2/3 vs 2/3/4 allocation only.
- SymPy expansion of general and anchor signed identities gave zero. Local lean/lake absent. Root import added; new CI success not yet confirmed.
Five failed prefix specializations recorded in local logs, all recovered with deterministic retry seeds. The symbolic arbitrary-d proof does not rely on finite extrapolation.
Exact remote/local blob matches: verify.py 513be61c710f606524650e825b749074b89b413c; undermark.py 4d1e4dfc5eee1395073814a6a42d7faeb51dd209; independent.py 686f157b5a8863c6b613b7e0b4f368d40b63178c; scan.py 3411bf75db62530eda4769de0d7ee0b7d5dbe07d; QuadrupleSatelliteBudget.lean aeade607b47e90ef0e4b7eb157778801f0b6a17f.
Local SHA256:
PROOF.md 42d5d1846809c08d177c536170d912f124b98bbe1543abcab48629829be59005 (remote condensed proof)
verify.py 509caec7b2e84ce47cbe354278cb602efb3e85ac0fb315b554af7b5f9d4072fd
verify.log 8eb99bb6cd9b475b5bd5c54a98aad1db88b35674391efc4b524ce3552d77b7fb
undermark.py 5365561f4a09e4d9a3ac15424b3d2c2d70f4a6b45922921b5b03de1886e0fbcb
undermark.log 5ad15eeff3cf04530f29197be3e122a211c2f664e032c043c4ab7513dc36a29b
independent.py 793caf80b06fb5a1c60d24f8f55f842c403ab5869a15582be90dc8da642b19ad
independent.log 65a4a72c2db9d89a79c74a4961fddf16add7873764e07dbee536012cdc9b53b2
scan.py 0277641219c6ca6fca55aa55a0190c7ecec0773586753f19df4a456d5a88ffb6
scan.log 81849a0037877ae18cae701401a45d177a7e00b4a9c699dc4a99cb3693d30c4e
QuadrupleSatelliteBudget.lean 76589a50ad97938457ff30a296da7a9b76569da4856d615f446a4b1ee385020b
No official submission, no old repository write. Remaining arbitrary-d external prefix rank and common mixed independence.
