# Actual verification and reproduction
Run from this package using Python and NumPy:
- OPENBLAS_NUM_THREADS=1 python -u check.py
- OPENBLAS_NUM_THREADS=1 python -u transfer.py
- OPENBLAS_NUM_THREADS=1 python -u -c "from transfer import control; [(control(b,c,p)) for b,c in [(103,116),(185,202),(291,312)] for p in (1013,1019)]"
- python -u arithmetic.py
- python -u summary_arithmetic.py
Transfer initial invocation stopped at (49,63) on the gate assertion (no rank test was performed). Published transfer.py corrects this input to (49,58); the remaining cases were executed separately unchanged, with outputs in transfer_resume.log. The 8 initial successful checks are in transfer.log, 8 resumed checks in transfer_resume.log, and 6 higher-floor checks plus one skipped outside-gate format in transfer_high.log. The code after correction matches the executed functions. There was no rank-dependent retry. The arithmetical cone count is an exploratory conditional count and is not part of any theorem here. Full arithmetic.py output hash was 862431aaee79ac81347c37e042265e6420a624d4; only its key counts are summarized in PROOF.md; the summary_arithmetic.log output is retained verbatim. No Lean or official checker. Published exact code/log blob IDs expected from local execution:
arithmetic.py 951c5b8b9b1a1fcbb0bfeb7d83a01b6922b48e93
check.py 6170da442b0e5db77247d4c0315032db73379641
summary_arithmetic.py 802fb181f0711db29f94b16b4d9e891d91e4b77e
transfer.py 82168b768f21bbc326ba99fd2ebecb7f0c52033d
check.log 8a8a47f68051e7fd5751a0d11a0c092a252bfe70
summary_arithmetic.log cc0d2093567d7e42ca8f8c508e3bbacfc92032f5
transfer.log 062f5d70152e1eb62ef35ccc99d586ab5fcf7e64
transfer_high.log 897cbe137f6af42561a9aa04e36d41bf8cb50951
transfer_resume.log 4757995fa17ac32ceb57984e646b92216cf97ac0
