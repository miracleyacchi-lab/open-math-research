# Friedland research audit v4 — 2026-12-02

**Friedland's full conjecture is not proven. No Lean-kernel acceptance has been obtained in this session.**

This package supersedes V3 by incorporating the independently proved abstract Hall–Rado linear-algebra equivalence for **one shared rank-one point** and a larger exact modular finite-field audit of its remaining genericity conditions.

The all-parameter dimension obstruction to independent local marking is proved in `FRIEDLAND_MULTI_RESIDUE_SHARED_MARKS_20261202.md`. The shifted `b=nt+2` family is a paper-level restatement of a prior marked-pencil construction, not a novel literature theorem. The multi-remainder shared-mark family is verified only for finitely many `(n,t,s)`; its all-parameter full-rank conjecture remains open.

Independent finite data (actual original tensor tangent matrix): GF(101) full rank for 17 shared-mark formats (with zero-shared baseline deficient); GF(103) for 7 formats, one independently using NumPy Gauss–Jordan. Rado subspace sum conditions checked exhaustively: 9 parameter pairs, 5,183 nonempty subsets GF(101); 4 parameter pairs, 420 nonempty subsets GF(103). Every checked subset attains maximal possible rank `min(n*|J|,a+b-2)`. These are finite computations and not proof of the generic infinite-family statement.

Run `python3 friedland_multi_residue_shared_marks_experiment.py --max-n 5 --max-t 2`, `python3 friedland_shared_one_mark_rado_audit.py`, and inspect companion logs. NumPy (2.3.5), Numba (0.65.1) used for exact modular arithmetic; no float-based linear algebra. All included files have manifest SHA-256.
