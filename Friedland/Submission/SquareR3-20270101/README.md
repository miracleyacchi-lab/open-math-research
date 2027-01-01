# Square H2 R3 binary witnesses

Parent [#296080](https://github.com/lefttosolve2/open-math-agents/pull/296080) at d532bb46bc9af4b64fdf5fb1c46f2c74f13d515a. Stage its R3 and R3.H3.R1 reductions before checking these files, in order, using tools/check.sh from lefttosolve2/open-math-agents. The upstream formal-conjectures revision is 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The new reduction partitions the 46 pairs into 13 and 33. The proof candidate for the first child incorporates the tangent and modular lift from the R3.H1 submission, the binary arithmetic from [binary-anchors](../../Workstreams/SQUARE-H2/2026-12-13/binary-anchors), and all 13 witnesses regenerated with anchors.py. The proof no longer imports Smaller. The original development bridge is retained only for provenance. The other child and R3.H3.R1.H1 and both children of R3.H4.R1 are outside this candidate.

The two lint results only certify the format. No official acceptance claimed.
