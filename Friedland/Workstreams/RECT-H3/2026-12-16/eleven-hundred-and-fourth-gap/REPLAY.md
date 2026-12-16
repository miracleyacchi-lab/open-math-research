# Exact replay

Use Python 3, NumPy, Node.js and a C++17 compiler, with assertions enabled and the sibling directories at their frozen versions.

```sh
sha256sum -c SHA256SUMS
python3 hundred.py > hundred.check
cmp hundred.log hundred.check
OPENBLAS_NUM_THREADS=1 python3 fourth_gap.py > fourth.check
cmp fourth_gap.log fourth.check
OPENBLAS_NUM_THREADS=1 python3 fourth_gap_residual.py > fourth-rank.check
cmp fourth_gap_residual.log fourth-rank.check
python3 core8.py > core8.check
cmp core8.log core8.check
python3 eleven.py ../first-gap-and-widthfree-third eleven.log > eleven.tsv 2> eleven-summary.check
cmp eleven-summary.log eleven-summary.check
python3 seven11.py > seven11.check
cmp seven11.log seven11.check
awk '$7=="ladder" {print $1,$2,$6}' eleven.tsv > ladder.expected
awk '{print $1,$2,$3}' seven11.check > ladder.seen
cmp ladder.expected ladder.seen
g++ -std=c++17 -O3 ../seven-eight-closure/quick.cpp -o eleven-quick
awk '$7=="rank" {print $1,$2,$6}' eleven.tsv | ./eleven-quick > eleven.check
cmp eleven.log eleven.check
```

The exact numerical statement for the large first axes is a rational covering argument. In ELEVEN, the fixed core tests and the finite-format rank replay are distinct; in FOURTH_GAP, integer transport checks and actual rank witnesses are distinct.

The independent predicate replay is `python3 -B audit11.py ../first-gap-and-widthfree-third`; compare its output against `audit11.log`. This verifies the scalar gates rather than inferring those ranks from a reproduced index.
