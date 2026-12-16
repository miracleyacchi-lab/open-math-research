# Exact replay

Use Python 3.10+ with assertions enabled; no packages required.

```sh
sha256sum -c SHA256SUMS
for n in hall_window centered fortyeight split_geometric; do
  python3 "$n.py" > "$n.check"
  cmp "$n.log" "$n.check"
done
```

The first three programs replay sufficient exact comparisons or integer slot assignments whose geometric implications are proved separately. The small split geometry diagnostic constructs actual normalized kernel supports and exact receiver slot matrices in GF(1009). It is evidence against bookkeeping errors only, not a premise for the general open-condition proofs.
