# Replay

Run `sha256sum -c SHA256SUMS`, `python3 narrow_check.py`, `python3 mixed_check.py`, and `python3 higher_check.py`. The first two scripts exercise exact arithmetic and reduced, actual-coefficient Vandermonde systems. The last checks only integer layout and incidence dimension gates. None proves the universal theorem by finite extrapolation or verifies Lean.

`mixed_agent.log` records the completed author replay of `mixed_check.py`; this check can take longer than the short arithmetic replay. It is a reduced first-jet system test. `narrow_check.log` and `higher_check.log` were rerun separately during this audit.
