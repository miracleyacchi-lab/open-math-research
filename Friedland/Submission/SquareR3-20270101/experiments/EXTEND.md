# 15-bit square pivot candidates

In this directory compile the trace generator with `g++ -O3 -march=native -shared -fPIC extend.cpp -o extend.so` and run `python extend.py` with the supplied anchors.py. The extlog columns are a, m, row count, seed, processed columns and pivot width. Each pivot uses the leading nonzero bit of the remaining column after eliminating earlier pivots in order. A skipped column uses index 32767. Generation is a precheck only. The actual candidate sources are in ../wide15 and ../extend15.

remaining.py generates the larger 14-bit input files from /tmp/distlog after the distinct coordinate search. The submitted files and checker verdicts are listed separately in ../audit.
