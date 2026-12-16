# Exact finite replay
    sha256sum -c SHA256SUMS
    g++ -O3 -std=c++17 -o /tmp/h3-seed10-orbit5 orbit5.cpp
    /tmp/h3-seed10-orbit5 1 1 | diff - verify.log
All arithmetic in the rank test is modulo 11 with nonnegative normalized residues.

Alternative smaller witness:
    g++ -O3 -std=c++17 -o /tmp/h3-seed10-orbit10 orbit10.cpp
    /tmp/h3-seed10-orbit10 3 3 | diff - orbit10-seed3.log
