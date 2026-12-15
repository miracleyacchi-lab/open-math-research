# Reproduction
From this directory:
    python3 check.py
    python3 local_rank.py   # requires numpy
    sha256sum -c SHA256SUMS
check.py uses exact integer arithmetic and seed 20261215; 40,000 proposed formats filtered to 1,863 actual H3 band instances (all in the mixed ownership sector); of those 1,810 nondivisible, 471 bridged, 1,589 strictly inside the adjacent interval. A sample of 180 builds the entire star assignment and checks counts, no self-routing and bridge cleanliness. 263,528 complete-complement constructions over t<=400. Rank gate inequalities checked exactly by cross multiplication. The code checks only a sample of real parameter formats; the theorem is the analytic argument in PROOF.md. local_rank.py checks two actual projected radial-plus-crossed-product systems for (38,47,50), over GF(1009): t=16 and s=8 quotient ranks 682,1170. These are local scalar blocks, NOT the entire true tensor tangent matrix or actual coupled bridges. No Lean or upstream verification. All reported tests completed.
