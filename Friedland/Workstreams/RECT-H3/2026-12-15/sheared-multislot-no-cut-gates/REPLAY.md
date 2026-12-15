# Exact finite-field replay

Run OPENBLAS_NUM_THREADS=1 python check.py (Python with numpy and sympy). It tests the constructed bin and genuine normalized divided-difference ranks, including leading-coefficient diagnostic tensor rows. Rank/inverse routines perform modular elimination. In derivative-only cases the used basis can be extended to the specified d-plane; observed full rank cannot decrease. Last column is a comma-separated list of overlapping categories, not a disjoint partition. The output includes M,K,d,ell,h, realized-rank,target-rank,bin-rank,prime,trial,used-derivative-count,tags.

Recorded 350/350; wrap 175, zero residue 37, underfull 124, derivative-only saturation 189, old cut failure 132. These are finite regression cases and do not prove global H3 or replace the symbolic argument. No Lean run. Source script and full log retained.
