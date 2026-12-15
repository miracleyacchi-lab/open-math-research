# Replay
Use Python 3 and NumPy for the exact finite-field check. In this folder:
  sha256sum -c SHA256SUMS
  python3 check.py
  python3 literal.py

check.py prints sample arithmetic/abstract packing controls (not actual tangent ranks), and 667+89 finite formula/geometry controls for the two infinite families. The analytic proof of all indices is in PROOF.md, not in the finite controls. In particular target cases have exact integer critical ranks and arithmetic inequalities; greedy allocation checks concrete abstract bins and unit-star budgets, while the actual-label Hall and the geometric gate are proved on paper.

literal.json stores the two arrays of explicit actual rank-one integer factors. literal.py uses exact GF(1009) elimination after taking the full radial quotient, not floating-point rank. It validates the stored factors; seeds are only used if the file is absent. The literal dimensions 810 and 3968 are full. Both factor lists are within the original polynomial grid. These two witnesses do NOT prove any infinite family by finite testing.
