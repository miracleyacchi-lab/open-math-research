# Executed audit, 2026-12-03
Run python verify.py; python extensions.py (generates WIDTH5_SEEDS.json). NumPy 2.3.5 / Numba 0.65.1. Integer exact modular elimination. Full raw logs and literal seeds in conversation ZIP.
verify.py:
square count 1009 29 literal 8
generic 1009 setups 30 prefix/ceil tests 675 literal 16 retries 0
global 1009 (4, 12, 10) r 20 rank 480 blocks [(190, 50, (50, 50)), (190, 50, (50, 50))] dense True retry 0
global 1009 (9, 34, 10) r 60 rank 3060 blocks [(1380, 150, (150, 150)), (1380, 150, (150, 150))] dense False retry 0
square count 1013 29 literal 8
generic 1013 setups 30 prefix/ceil tests 675 literal 16 retries 0
global 1013 (4, 12, 10) r 20 rank 480 blocks [(190, 50, (50, 50)), (190, 50, (50, 50))] dense True retry 0
global 1013 (9, 34, 10) r 60 rank 3060 blocks [(1380, 150, (150, 150)), (1380, 150, (150, 150))] dense False retry 0
family arithmetic 5000
ALL_CHECKS_PASSED
All 50 odd square constructions check determinant identity at five eta values (250); literal normal constraints and independent transpose ranks. All odd squares use eta=2; even squares eta=0. Maximum width 31.
extensions.py:
projection 1009 cases 50 literal 42 full 45 retries 0
projection 1013 cases 50 literal 42 full 45 retries 0
width5 seed 3 8 qfloor/qceil 4 5 rank [(118, 120), (118, 120)]
width5 seed 3 10 qfloor/qceil 7 8 rank [(147, 150), (147, 150)]
width5 seed 3 11 qfloor/qceil 9 10 rank [(164, 165), (164, 165)]
width5 seed 4 7 qfloor/qceil 8 9 rank [(138, 140), (138, 140)]
width5 seed 4 8 qfloor/qceil 11 11 rank [(160, 160), (160, 160)]
width5 seed 4 9 qfloor/qceil 13 14 rank [(177, 180), (177, 180)]
width5 seed 4 10 qfloor/qceil 16 17 rank [(199, 200), (199, 200)]
width5 seed 4 11 qfloor/qceil 18 19 rank [(216, 220), (216, 220)]
width5 seed 3 12 qfloor/qceil 10 11 rank [(176, 180), (176, 180)]
width5 seed 3 14 qfloor/qceil 14 14 rank [(210, 210), (210, 210)]
width5 seeds 10
width5 exceptional 1009 7 q 3 adjacent ranks [101, 104, 105]
width5 exceptional 1013 7 q 3 adjacent ranks [101, 104, 105]
width5 exceptional 1009 9 q 6 adjacent ranks [130, 134, 135]
width5 exceptional 1013 9 q 6 adjacent ranks [130, 134, 135]
unresolved width5 exploratory 1009 7 expected 101 105 observed {(101, 104): 20}
unresolved width5 exploratory 1009 9 expected 135 135 observed {(134, 134): 20}
unresolved width5 exploratory 1013 7 expected 101 105 observed {(101, 104): 20}
unresolved width5 exploratory 1013 9 expected 135 135 observed {(134, 134): 20}
ALL_DECLARED_EXTENSION_CERTIFICATES_PASSED
The original exploratory failures are retained. At final review, the independent concurrent Koszul proof for b=7 and our extension to b=9 established characteristic-zero upper bounds ambient-1. The literal adjacent ranks give exact corank one at both exceptional thresholds; all other q at those dimensions follow by deletion/addition. Initial seed search tried 100 candidates each for b7/9 at a3 in GF1009 and failed to certify the thresholds; successful seed list excludes these. Initial streaming invocation failed before creating files; direct shell execution succeeded.
Local git hashes: helpers.py c188ccf096865a0523947efdc99f2ebb0097f726; verify.py f4d398bbfe166699a6c04ca4e23d6636a5c089f6; extensions.py f983e788eee52031e267a0b64506ce451df7d394; raw audit.log 7df80e54eba1833165c6d0af4e38c823a25ac1ed; raw extensions.log d49485c30d3a86e1b92c735ef84873509af7d390; WIDTH5_SEEDS.json 52f32dc45a0735122fbac3a694cd8a4c65ea0502; WIDTH5_DEFECT_SEEDS.json ed1cf33232c93c72a37715edc8abececa4c44f48. Local Lean/lake absent. No new formal geometry/official acceptance.
