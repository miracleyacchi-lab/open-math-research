# Evidence and reproducibility

- Run python3 verify_arithmetic.py to reproduce arithmetic.log. This checks the displayed identities and integer ceilings on a sample, not a mathematical-rank certificate. The general identities and bounds are proved in the manuscripts.
- Run sha256sum -c SHA256SUMS to check the saved manuscript, theorems, and replay integrity.

- Run node verify_mobius.mjs for the fixed GF(1009) actual tangent certificate (mobius-exact.log). Run python3 a14_gap8_replay.py (NumPy) for the gap-8 atlas; a14-gap8.log distinguishes exact ranks and integer flow cuts.

- Compile with g++ -std=c++17 -O3 certify_plateau_seed.cpp -o certify_plateau_seed and run it to reproduce plateau-seed.log. It tests only a sufficient integer inequality for independent starts, not tensor rank. The 128 misses are preserved; the proof of the quadratic-width result does not use the search.
