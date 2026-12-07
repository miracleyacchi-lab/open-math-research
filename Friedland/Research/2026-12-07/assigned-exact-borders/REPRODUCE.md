# Reproduction

Compile with `g++ -O3 -march=native -std=c++17 rank101.cpp -o rank101`.

Run in order:
```sh
python -u width_one.py
python -u residual_core.py
python -u residual_dominance.py
python -u reduced_border.py
python -u reduced_border_strong.py
python -u prefix.py
python -u reduced_border_exact.py
python -u anchor_scan.py
python -u exact_anchor_scan.py
```
All checks are exact integer arithmetic or finite-field modular elimination. Python3.13.5, NumPy2.3.5. Summary contains verbatim selected stdout lines. Full local detailed proof and raw logs in FRIEDLAND_ASSIGNED_EXACT_BORDERS_20261207.zip, SHA256 f809783a7ac010d4b2dd068a5b16cf1eff7c4ecbed2156a640c44e6d10ff9547. Finite derivative failures for q0=1,d0=2 are retained; required d0=3 witnesses succeeded. Original assigned parent remains open and no Lean kernel check was performed.
