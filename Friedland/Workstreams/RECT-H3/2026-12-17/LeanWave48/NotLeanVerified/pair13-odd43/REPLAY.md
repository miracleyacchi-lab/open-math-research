Run `sha256sum -c SHA256SUMS`, then `python3 -B pair13_check43.py` from
this folder. This is a standalone modular verifier using only Python's
standard library. It reconstructs the ordinary matrix, two independent
kernel vectors, and all 43 pair tests from the supplied q=37 chart data;
it does not call the search. It typically uses well below one second.
Expected line:

```
a 13 q 37 ordinary 46 48 rank 46 nonzero paired determinants 43 sha256 bc28cab5e3b177fc767206e2c0549fdde8d2a215ed9ba976730a0788d94b52e5
```

`search/` is optional provenance. It finds a candidate by swapping one
column at a time scoring exact 3×3 minors in the temporary three-variable
kernel. It does not establish nonexistence of another seed, and it need
not run in order to verify the fixed data. The time cap only governs
search; the fixed-data verifier has no early stopping rule.

The exact infinite extension and both assemblies are in PROOF.md. This
packet does not contain a Lean reproduction, some required compiler
objects, or a run of the official checker. No Lean job was launched to
produce or check these finite data.
