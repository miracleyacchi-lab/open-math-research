# Replay
    python3 check.py
    sha256sum -c SHA256SUMS
even_reference.py and odd_reference.py are unchanged copies of the fixed G12/G14 check.py (SHA1 blobs da75e0cb9b87e1260410bc8f9f4375e8b60d866b and 95521ec5c1eefc2e90cc111a3fb6e4e8b851c2a8). even4.py and odd1.py adapt the exact allocations to G15 as stated. Random but reproducibly seeded format filtering: d=1, 18 real strict formats, all nondivisible, 6 full allocations; d=4, 14 real formats, all nondivisible, 6 full allocations. All counts/bridge cleanliness passed. No new finite field matrix rank, no Lean, no official submission. The proof is analytic.
