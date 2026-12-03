# Friedland研究資料 v2 — 2026-12-02

**Status: original conjecture open, no new Lean-kernel verification.** This archive preserves the previous three-rank-band and perfect rectangular-family papers plus the newly checked shifted rectangular family and the multi-remainder shared-mark research. New reports distinguish mathematical proofs (M), finite exact modular computation (C), and unproved generic hypotheses (O).

Files beginning `FRIEDLAND_...md` contain the standalone paper-level arguments and qualifications. Scripts beginning `friedland_...py` reconstruct original tangent Jacobians, never floating-point ranks, and their `.log` files record the exact checks. For a direct independent finite audit of the new candidate:

```
python3 friedland_multi_residue_rank_budget_audit.py
python3 friedland_multi_residue_shared_marks_experiment.py --max-n 5 --max-t 2
python3 friedland_multi_residue_shared_marks_experiment_gf103.py
python3 friedland_multi_residue_schur_residual.py
```

These four scripts require NumPy (tested 2.3.5) and Numba (tested 0.65.1), plus the included local-rank helper scripts. The proven **method-specific impossibility** of disjoint marking follows algebraically for all n,t,s; the numerical success of the cross-block shared marks for 12 formats does not prove existence for all n,t,s. This is the remaining research gap.

The shifted b=2+nt family is independently unpacked from, and logically **subsumed by**, the prior published user-research paper `FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md`, which itself has not been accepted in Lean. No claim of priority or overall solution is made.
