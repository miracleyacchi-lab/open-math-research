# Final complement: reproduction

Run with assertions enabled. Use Python 3.10+, Node.js and standard integer arithmetic. No external packages are needed for these final replays.

```sh
sha256sum -c SHA256SUMS
python3 coverage_counts.py > coverage_counts.check
cmp coverage_counts.log coverage_counts.check
python3 -B packets31.py > packets31.check
cmp packets31.log packets31.check
python3 -B lower.py > lower.check
cmp lower.log lower.check
node upper35.mjs > upper35.check
cmp upper35.log upper35.check
for n in 0 1 2 3; do
  node lower34.mjs --shard=$n > "lower34.$n.check"
done
cat lower34.0.check lower34.1.check lower34.2.check lower34.3.check > lower34.check
cmp lower34.log lower34.check
```

The dependency-pinned prior branches carry their own replays. LOWER and PACKETS31 replay exact allocations in proved geometric gates, and UPPER35 and LOWER34 replay exact auxiliary differential systems. Neither final upper script claims that sampled ambient Jacobians prove a width theorem. A complete independent lower34 four-shard replay matched the frozen log.

When independently reproducing UPPER47's optional large CSV digest, redirect the Node output to a regular file first and then run sha256sum on that file; the default replay above is unaffected.
