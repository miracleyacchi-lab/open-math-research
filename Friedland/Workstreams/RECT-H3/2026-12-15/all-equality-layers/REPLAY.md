# Reproduction and diagnostics
Run from this directory: 
    python dp_ratio_check.py
    python check.py
    python literal_test.py
    sha256sum -c SHA256SUMS
Python 3 + NumPy, GF(1009) in literal check. Prior_check.py carried unchanged from G5–G7, same base.py and prior_rank.py. 
- ratio.log: 19,454 exhaustive bounded masks/ranks; 480,646 DP recurrence states for the stronger minimum identity. These finite diagnostics are not the arbitrary-rank proof (paper G8).
- arithmetic_fast.log: 23,200 exact nondivisible triples (9<=a<65, a<=b<130, exact c interval, all t>=4); 13,998 fail former rounded-budget gate. 820 actual sampled schedules with 1,348 bridges, checking owner budgets, no self-assignment, clean two-source bridges and symbolic rank cost gates. This is a bounded diagnostic.
- literal.log: seven restricted actual-cross checks including both parities and mixed-size bridges; two full actual finite-epsilon conormal tests. All pass.
- Initial larger exact-DP schedule scan used check_initial.py; at the checkpoint it had not produced a final result and is NOT included in reported counts. The faster completed scan uses the proved proportional bound and a greedy exact subset sum for a complete multiset. check_initial.py and literal.log preserve how initial literal tests were run (literal_test.py imports check instead of check_initial; to repeat the exact first schedule algorithm change that import). No combined rerun after this minor speedup claimed. All completed checks counted separately from papers and Lean.
