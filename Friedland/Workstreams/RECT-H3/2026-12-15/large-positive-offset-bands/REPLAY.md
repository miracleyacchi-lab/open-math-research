# Replay
Use Python 3 standard library:
- python3 check_constants.py: exact rational monotonic coefficient inequalities for t=14..23, all residuals above G21 through G22, all q=1..t-2, evaluated at uniform L0 and positive L coefficient. 15,200 triples.
- python3 check.py: samples actual admissible c intervals, tests each small rank inequality for every relevant r, aggregate lower bound, budget, Hall matching and bridge cleanliness on selected complete actual integer routes.
- python3 check_upper_examples.py: complete G23 route at d=t(t-7) within canonical adjacent layer for t=21,24,40,64.
- sha256sum -c SHA256SUMS.
Finite checks do not prove the general theorem; the analytical proof and inherited geometry are in PROOF.md and fixed dependencies. No new full original tangent rank or Lean verification.
