# Exact finite-field replays
    sha256sum -c SHA256SUMS
    g++ -O3 -std=gnu++17 -o /tmp/h3_fixed_prime fixed_prime_any.cpp
    /tmp/h3_fixed_prime 5 40 43 <layouts/12-30-37-K43-F1.in | diff - smallchar-5-12-30-37.log
    /tmp/h3_fixed_prime 97 5 32 <layouts/12-62-65-K32-F1.in | diff - fixed-prime-12-62-65-K32-F1.log
    /tmp/h3_fixed_prime 163 5 162 <layouts/12-139-141-K162-F1.in | diff - fixed-prime-12-139-141-K162-F1.log
    /tmp/h3_fixed_prime 283 5 94 <layouts/10-154-155-K94-F1.in | diff - fixed-prime-10-154-155-K94-F1.log

The last three rely on the same matrix layout and seed rule as the
original prime-enumerator run. Capacity search scripts are not used
by these replays; every saved coordinate layout is independently
enumerated by the verifier.
