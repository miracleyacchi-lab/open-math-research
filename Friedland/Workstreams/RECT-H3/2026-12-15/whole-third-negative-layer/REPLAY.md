# Reproduction

1. Run sha256sum -c SHA256SUMS and python3 check_complement.py.
2. Run python3 full_gf4.py > replay-gf4.log and compare with full_gf4.log. Optional positional indices (zero-based) choose a subset. All seeds are locked, and the replay uses Python's exact integer bit operations over GF(4). Larger formats can take minutes. The certificate hash identifies the full fixed mark data.
3. Separately run the finite GF(1009) checks: python3 a5_finite_derivative.py (NumPy; all 8 a=5 complement), node six_axis_alternative.js (3 original tangent matrices), and python3 seven_axis_replay.py (NumPy; all 6 a>=7 complement). Their logs separately identify those minors or exact derivative reductions. The code intentionally asserts literal rank conditions before any full-rank implication.
4. Read the proofs for the infinite ranges. No finite calculation stands in for the arithmetic exhaustion or any generic rank assertion. Replaying does not submit to Left to Solve.
