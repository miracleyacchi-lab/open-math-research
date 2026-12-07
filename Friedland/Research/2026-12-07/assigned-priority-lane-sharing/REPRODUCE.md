# Reproduction and scope

From this directory, use the exact previously executed dependency files in ../assigned-reduced-core-routing (scan.py blob 14e8233880ab61d898b58c48775d19c80a12192e, routing.py blob 15da1d9341b53ba55813da1071966fa809dd285e, verify.py blob f0696c0294d41d7beee28d672336217c9ac0934b).

```sh
export PYTHONPATH="../assigned-reduced-core-routing:${PYTHONPATH:-}"
python -u lanes.py
python -u family_arithmetic.py
OPENBLAS_NUM_THREADS=1 python -u check_lane.py
```

All six uploaded scripts/logs have identical Git blob hashes to executed local files. The first broader scan timed out; the optimized d=4..40 run completed. The optional large-family modular test for t=4 timed out before returning a complete rank. It is NOT counted as a successful numerical rank test. The unbounded-family paper proof and 10000 exact integer checks are independent of that incomplete test. No Lean/lake, official checker or dense original Jacobian was executed in this round. The current theorem proves sufficiency of a priority schedule, not existence for every format.

Exact local ZIP friedland_priority_lane_audits_20261207.zip, 10 entries, SHA256 c249fc5531b7ac0099c8528673d5473485ecbfe16da68cf56f1ddc1debf89dfa; all nine manifest hashes and ZIP CRC checked.

Local SHA256:
```
9dd496545adc2247b5fb541a092ff455a886facc28b0d0dfbae16d8271e424e1  lanes.py
f54331abfa40d2f6f251e33634652690e0b1189dfb45244369ab1327cf7eef70  lanes.log
5414b0cc0fe56f35def0ac5ceff5c166021f4ea6c8b8ae94d956cfc2839e3368  check_lane.py
59bacb025c988a9a72d915fb831194bdfe7aafc1819281e412f99b058e6c641d  check_lane.log
513842cd8972bf5fd48c9937ef8122f4d377eab5e2e3541493f2aa7c5503e434  family_arithmetic.py
5ec9403d14e0ece56aac2666e16b0c470f2341df6146c0011385940dcda84406  family_arithmetic.log
```
