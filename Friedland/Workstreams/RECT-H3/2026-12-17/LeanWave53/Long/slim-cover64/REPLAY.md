# Replay

With Python 3.10+ (assertions enabled, standard library only) and a local git checkout containing both fixed commits:

```sh
set -e
sha256sum -c SHA256SUMS
python3 replay.py /path/to/open-math-research > actual.log
diff -u replay.log actual.log
```

The manifest's two fixed upstream blobs are byte-compared and the source hash enforced before executing the original arithmetic. The tab-separated columns are first-axis lower and upper bounds a,A; aspect endpoints x,z; integer layer s; ratio endpoints lo,hi; and the proposed exit. Boundaries are [a,A], [x,z], (lo,hi]. No original split tree, optimizer, earlier witness or online service is needed.
