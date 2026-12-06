# Executed exact audits, 2026-12-06
Run python audit.py; python sweep.py; python bounds.py; python literal.py (NumPy + Numba; exact integer modular elimination). Seeds in source. No random retries in reduced sweeps. All computations refer to the actual regularized grouped factors, not independent row spaces.
- Stratified audit: 182 cases, 176 full, the 6 failures all excluded 3x3x3,3x5x5,3x7x7 in both fields, each residual corank 1. 62 line cases,60 full. No sampled line case with t*single>=n failed.
- Exhaustive finite box: 3<=a<=9,a<=b<=12,b<=c<=min(26,(a-1)(b-1)), excluding prescribed exceptions, positive prior largest-axis radial corank only. 587 distinct formats, all full in each field GF1009/1013. 62 perfect,75 line formats all full. One one-hot sample in GF1013 falls below generic rank; dense matrix succeeds. No full reduced failures. Not a finite reduction of original universal conjecture.
- Literal original Jacobian: 28 checks, 28/28 rank >= limit bound, 24 full (20 nonexcluded expected-rank checks and four further arbitrary-axis grouped cases), four excluded controls corank 1. Original checks independent of quotient matrix construction. First run failed because coverage.py shadowed Numba coverage; renamed bounds.py and reran successfully.
- Bounds box a3..18,b<=25,c<=60 critical, excluding exceptions: 9164 formats. Prior largest-axis radial cap zero679, all-axis generalized radial1138, one-hot1138, after prior gcd divisibility1162. Additional483 relative to prior radial criterion,392 with a>=5; 24 rounding-only. Sum caps respectively3962870,2431402,1224646,1209566. One-hot improves prior radial cap for8485 forms. 768 perfect,436 rounded zero. This compares selected criteria, NOT count of new literature ranks.
Exact sweep log:
SWEEP 1009 cases 587 full 587 perfect 62 perfect_full 62 line 75 line_full 75 baseline_sample_deficit 0 onehot_sample_deficit 0 failures []
SWEEP 1013 cases 587 full 587 perfect 62 perfect_full 62 line 75 line_full 75 baseline_sample_deficit 0 onehot_sample_deficit 1 failures []
Local detailed proof and raw logs in conversation artifact. SHA256:
eaa2afe7cbecad1716829a33eeed08babda5510ee261e81cc3d148e4049004ef PROOF.md (local detailed version)
bf686a9546e355a05cdbdc761fb000a46f2e05bb0968c22f5fe5469efb95c560 audit.py
d5fcdb8af900731135778a5c49155987a2a44854781b8f60fbb7da4916ea07c5 audit.log
7f7d0604e3fa0500383aceb154fe8e42818e004b257ebe0414d4694f09236f1a bounds.py
c8bcb5290f8d7096121b2716022ed51b634eab08b3017e6fbeb26a8bacfe6282 bounds.log
afdfe2fc134c8e16d5393eb9c0e220e99da961443ec4094b70fbb015ecbb2327 literal.py
0e0117e5956f5a54acfe874536cbe79cef8b91460ac5bf15beac728a49261ed1 literal.log
ed07a3093b73869ce7b98b715dffeda57ce1f092cea479b57aa4ae6e3dc3a96c sweep.py
e9d677b102b1b1fce9155e2b353f2a6c7cfc6875ab2e5e6df0554a89ecc8c679 sweep.log
06a1d74083c86fc9aeb6df99efe0c96bb31bb76388eebd6f5ee3d3e81fd1c6b6 RemainderRoutingArithmetic.lean
