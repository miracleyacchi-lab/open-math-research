# Replay
Run from this directory:
  sha256sum -c SHA256SUMS
  python3 count.py
  sha256sum cases.json  # expected 844b6d17dd85bf6d8b5ea9943689997785b9126f820f66caea3845984380b747
  python3 replay.py
  python3 literal.py   # numpy required, exact GF(1009), stored explicit factors
  python3 negative_check.py
ray_thresholds.json is an unchanged dependency snapshot from G33. cases.json is regenerated rather than stored. Positive finite replay: 7866 actual allocations and one literal full-rank witness. Negative: 11 exact abstract packing examples, not actual full ranks, not a proof by finite samples. The general Hall/rank proof is NEGATIVE.md. Compare printed output with the corresponding .log files.
