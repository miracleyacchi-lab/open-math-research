# Untrusted source generators for mixed and transposed GF(5) certificates

Only Lean's normal kernel checks successful certificates. The scripts
below regenerate candidate source text; they do not prove rank. Place
this directory beside the archived five-tools and five-speed folders.
Python 3, NumPy and a C++17 compiler suffice for the comparison test.

    cd short-tools29
    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python3 compare.py > /tmp/short-compare.log
    diff -u compare29.log /tmp/short-compare.log

This regenerates exactly three inputs, not all terminal data. The checked
input hash is the source digest in each archived packet. On a fresh run
the folders may be flattened on LEAN_PATH. Follow the packet ORDER files.

To generate a full batch, in an empty working directory with five-tools
and five-speed as immediate children, and this directory beside them:

    c++ -std=c++17 -O3 five-speed/inverse5.cpp -o five-speed/inverse5
    p=12-69-70
    python3 five-speed/compact_gen.py five-tools/seeds/$p-K*.in five-tools/seeds/smallchar-5-$p.log
    python3 five-speed/five_slim.py "$p"
    python3 short-tools29/zip29.py "$p"

The first 12-69-70 packet uses the older compact elaborator, all later
packets use the fast front end for the same compact5Expand expressions.
The compressed checker compares every row after a kernel-checked two-slot
inverse lookup and a packed inner product. Use only when every B-weight has
multiplicity at most two, the first-axis weights are standard and a≤n,
and the number of prototypes including anchors is between 1 and 12.

For 10-92-97 replace p above, stop after five_slim.py and use instead:

    python3 short-tools29/mixed29.py
    python3 short-tools29/mixed_join.py

Here the kernel rechecks 76 representative degree products and the
terminal applies the reflection lemma for the other 75 degrees. No
matrix entries or permutations are assumed valid because of generation.
