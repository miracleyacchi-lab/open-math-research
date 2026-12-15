# Replay
- OPENBLAS_NUM_THREADS=1 python check.py: 180 selected transfer tests, 100 arbitrary colorings, exact GF(1009) rows; check.log.
- Focused cases explicit in focused.py (40 exact trials, including repeated anchors with class size 3 and donors transferring all their ordinary labels). 
- python short_gate.py 4 580: short_gate_exact.log; exact arithmetic only. Inspect last line and per-a summaries. Required regression: tracks=333506, failures=335, largest failing a=40. All a>=41 run passes (up to 580; pinned theorem for a>=581). No extrapolation of sampled ranks.
- SHA256SUMS verifies delivered package.
