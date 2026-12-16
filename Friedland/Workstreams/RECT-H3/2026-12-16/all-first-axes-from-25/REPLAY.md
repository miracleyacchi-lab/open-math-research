# Exact replays

Use Python 3 and Node.js, no additional packages. Run with assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 braid_window.py > braid.check
cmp braid_window.log braid.check
python3 projective_cover.py > projective.check
cmp projective_cover.log projective.check
node upper47.mjs > upper47.check
cmp upper47.log upper47.check
```

The BRAID coverage certifies exact sufficient inequalities on 993,694 intervals, not format-by-format numerical ranks. PROJECTIVE is an exact interval dominance and contact proof. UPPER47 checks all bounded integer eligibility and 117 explicit auxiliary component matrices; the 47 marked records are chosen by the exact replay. Use the optional two SHA replays in UPPER47 §4 to reproduce the entire manifest and certificate index.
