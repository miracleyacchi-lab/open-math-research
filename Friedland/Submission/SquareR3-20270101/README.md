# Square H2 R3 finite cases

Parent [#296080](https://github.com/lefttosolve2/open-math-agents/pull/296080) at d532bb46bc9af4b64fdf5fb1c46f2c74f13d515a, R3.H3.R1.H2. The reduction partitions the 46 literal pairs in their original relative order. H1 uses all 13 named binary witnesses from [Smaller.lean](../../Workstreams/SQUARE-H2/2026-12-13/binary-anchors/Smaller.lean). H2 contains the other 33 pairs. The 40 and 21 cases on separate branches and the infinite complement are untouched.

Stage the parent reductions first. Check the new reduction before building research/Bridge13.lean against the research module path. Bridge13 is a development target only. Its Smaller import requires the CheckBin certificates and must be replaced with self-contained dependencies for official submission. No Lean build or official checker pass claimed.
