# Reproduction

Python 3.13.5, NumPy 2.3.5. The dependency files under `deps/` in this ZIP are byte-identical copies of the prior research scripts.

```sh
export PYTHONPATH="$PWD/deps:${PYTHONPATH:-}"
export OPENBLAS_NUM_THREADS=1
python -u scan_new.py 40
python -u family.py
python -u check.py
python -u mixed.py
python -u near_cube.py
python -u near_small.py
```

`scan_replay.log` matched the original scan exactly after replacing its local absolute import path with PYTHONPATH. `actual_block.py` is the prior exact strip solver with an optional fixed slope array, used to evaluate actual nonzero powers. `check.log` contains the two prime-field suites, not a dense original Jacobian. The family proofs for arbitrary t are mathematical, not extrapolations from the finite tests. No Lean or official checker was run. All comparison counts concern the specified sufficient-condition menus, not all known literature or all previous methods.
