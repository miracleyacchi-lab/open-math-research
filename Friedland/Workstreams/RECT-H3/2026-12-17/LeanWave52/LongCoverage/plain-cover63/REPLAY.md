# Reproduce the rational certificate

Use Python 3.10 or later with assertions enabled, its standard library, and git with both fixed commits locally available in a checkout of miracleyacchi-lab/open-math-research. From this directory:

```sh
sha256sum -c SHA256SUMS
python3 replay.py /path/to/open-math-research > actual.log
diff -u replay.log actual.log
```

The script reads the named blob at two commits, enforces byte equality and a pinned SHA256 before execution, and calls the original construction, split and box routines. The tuple (a,A,x,z,s) is lower/upper first axis, lower/upper aspect, and integer layer. Every original special leaf has exactly one row in cuts.tsv; duplicate and unused entries are rejected. Column axis indicates Q (successive rational cuts in sixteenths, left-open) or a (integer upper endpoint of the first piece). The labels in after are re-evaluated, not trusted. No network, external packages, temporary Lean installation or rank sampling are required.
