# Exact replay and limits

```bash
set -eu
sha256sum -c SHA256SUMS
diff -u check-five-thirds.log <(python3 check-five-thirds.py)
diff -u check-coefficient-two.log <(python3 check-coefficient-two.py)
diff -u check-contact-bounds.log <(python3 check-contact-bounds.py)
diff -u cut-test.log <(python3 cut-test.py)
```

All scripts use exact integer or rational arithmetic and run with assertions enabled. The first three check endpoints and selected parameter inequalities, not tensor ranks. For CUT_TEST, the script exhausts 78,630 profiles in 13 stated formats. The accompanying paper proves why each branch rejects an actual defect; the computation is a finite certificate completing those formats, not a proof obtained by numerical extrapolation. Each successful general family additionally uses its analytic argument. No Lean or official checker was run.
