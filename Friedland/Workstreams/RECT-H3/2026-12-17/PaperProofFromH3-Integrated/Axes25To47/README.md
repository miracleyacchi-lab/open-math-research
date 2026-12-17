# Middle axes: master rows 8–12

- [Formula-by-formula dispatch](DISPATCH.ja.md), using the fixed original proof and audited geometric bridges.
- [Actual stationary dependency for the outer branch](STATIONARY-25-47.ja.md): explicit band-specific correction to the old capacity algebra, compatible with the already proved geometric short-batch lemma. The row 8 long selection consumes this, not a result limited to \(a\ge48\).
- The exact frozen LINEAR_MIXED arithmetic replay is copied unaltered under source/. Run the commands below for byte comparison to the original log, a scope-specific replay, and source-blob verification. The clipping changes only the range of the outer loop; no finite rank testing.
- Existing genuine derivative, quotient and contact theorems are explicit citations; not independently re-proved here. There is no new route, Lean run or official submission.

    python3 audit_rows.py | diff - clipped.log
    python3 source-manifest.py /path/to/authorized/checkout | diff - SOURCES.txt
