# Exact arithmetic reproduction

    sha256sum -c SHA256SUMS
    g++ -O3 -std=gnu++17 -o /tmp/recth3_mixed_radix mixed_radix.cpp
    g++ -O3 -std=c++17 -o /tmp/recth3_binary_blocks binary_blocks.cpp

Use the commands below; the complete stdout is supposed to match the
named log. The narrow-upper verification is the slowest of the listed
positive exact replays.

    /tmp/recth3_mixed_radix 10 31 38 17 103 2 | diff - 10-31-38.log
    /tmp/recth3_mixed_radix 10 71 73 31 311 1 | diff - 10-71-73.log
    /tmp/recth3_mixed_radix 10 92 97 151 907 1 | diff - 10-92-97.log
    /tmp/recth3_mixed_radix 12 23 25 17 103 1 | diff - 12-23-25.log
    /tmp/recth3_mixed_radix 21 21 235 29 59 1 | diff - upper-21-21-235.log
    /tmp/recth3_binary_blocks 10 31 38 17 300 | diff - binary-10-31-38.log
    /tmp/recth3_binary_blocks 10 71 73 31 120 | diff - binary-10-71-73.log
    /tmp/recth3_binary_blocks 12 23 25 17 300 | diff - binary-12-23-25.log
