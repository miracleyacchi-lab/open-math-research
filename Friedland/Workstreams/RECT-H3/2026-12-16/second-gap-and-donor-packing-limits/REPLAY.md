# Exact independent replay

Run with Python 3 and NumPy, assertions enabled:
```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 python3 second_gap.py > /tmp/second-gap-gates.log
cmp second_gap.log /tmp/second-gap-gates.log
OPENBLAS_NUM_THREADS=1 python3 second_gap_residual.py > /tmp/second-gap-rank.log
cmp second_gap_residual.log /tmp/second-gap-rank.log
python3 packing.py > /tmp/donor-packing.log
cmp packing.log /tmp/donor-packing.log
```
The integer replay selects sufficient proved constructions. The rank replay proves the final single-format joint rank modulo 1009. The tiny packing comparisons are diagnostic, not premises of the exact packing theorems. Both literal packing examples verify all cluster caps and deficits and use the pinned characteristic-zero tangent construction.
