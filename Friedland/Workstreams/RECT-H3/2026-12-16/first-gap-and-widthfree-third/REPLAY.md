# Exact replay

Run the following in this directory with assertions enabled, NumPy, Node.js, Python 3 and a C++17 compiler. Use the byte-for-byte `quick.cpp` from
[the previous fixed archive](https://github.com/miracleyacchi-lab/open-math-research/blob/b505b83240697dd4a9fd9153709471ad18f56122/Friedland/Workstreams/RECT-H3/2026-12-16/seven-eight-closure/quick.cpp), SHA-256 `8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826`. The manifest is regenerable and its checksum is listed in [THIRD](THIRD.md).

```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 python3 first_gap.py >first.check
cmp first_gap.log first.check
OPENBLAS_NUM_THREADS=1 python3 first_gap_residual.py >first-residual.check
cmp first_gap_residual.log first-residual.check
node nine-twentyfour.js >nine.check
cmp nine-twentyfour.log nine.check
node nine-ten.js >nine-ten.check
cmp nine-ten.log nine-ten.check
python3 nine-ten.py <nine-ten.check >nine-ten-py.check
cmp nine-ten.py.log nine-ten-py.check
python3 third.py >third.tsv
awk '$7=="rank"{print $1,$2,$6}' third.tsv >third.txt
g++ -std=c++17 -O3 quick.cpp -o quick
./quick <third.txt >third.check
cmp third.log third.check
./quick <ten.txt >ten.check
cmp ten.log ten.check
python3 third_audit.py third.tsv third.check >third-audit.check
cmp third_audit.log third-audit.check
sha256sum third.tsv third.txt
```

The first-gap packet table and the bounded third-width manifest have explicit independent checks of completeness. The 576 profile checks in the nine-to-twenty-four result are exact integer allocations and do not sample any ambient rank.
