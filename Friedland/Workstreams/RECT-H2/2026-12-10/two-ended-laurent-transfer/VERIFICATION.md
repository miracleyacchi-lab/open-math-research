# Verification
Python with NumPy 2.3.5, exact int64 modular arithmetic. No floating rank estimates. Execute from this directory:
- OPENBLAS_NUM_THREADS=1 python -u check_twoend.py 14,17 18,21 19,23 69,84 71,86 75,90 86,100
- OPENBLAS_NUM_THREADS=1 python -u check_twoend.py 69,84 71,86 75,90 86,100 99,120
- OPENBLAS_NUM_THREADS=1 python -u check_twoend.py 154,186 168,195 255,288
- python -u arithmetic.py
The first command timed out after the 17 completed output lines in check.log, during original-tangent elimination for (19,23), GF1019. Initial attempted streaming execution did not run. The remaining reduced tests were completed by the two subsequent commands (check_resume.log, check_high.log). Do not count the interrupted original matrix as verified. No rank-dependent retries; same deterministic weight inputs. Arithmetic script was locally run with --prior pointing at the retained prior package, with unchanged gate functions; the default path is its sibling in the repository. The prior functions are used only for the stated finite comparison. No Lean verification or official checker. Exact executed local Git blob IDs:
arithmetic.py 741b0e65c45c19eb4f3764f2d71fb303e981e326
twoend_gate.py 3eb65e7f0757b32af3b19505fbc51700174f7b74
check_twoend.py d9ffa7af87ed9f47c128a28e7e28fdb90128744c
arithmetic.log 5bf036344343361621790e82e7e5f6699e4378a0
check.log 60756aa6c3174fa2cdbc5d9c20f23a405ed0feaf
check_resume.log 15080ca336d37d852bf43557aaa68373aed0cdf0
check_high.log 5effb5115d40700a00c01ba2fda4357d3c29545d
