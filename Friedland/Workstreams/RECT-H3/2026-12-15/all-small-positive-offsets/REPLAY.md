# Replay
    python3 check.py
    python3 gate_check.py
    python3 local_rank.py
    sha256sum -c SHA256SUMS
check.py seeded actual-format filtering: 554 strict formats at 10 selected offsets, 39 full assignments across offset/parity types, including mixed and unmatched targets; tests counts and clean disjointness. even_reference.py and odd_reference.py are fixed prior G12/G14 check.py copies used in adaptation. gate_check.py verifies 2,936,832 exact integer mixed scalar rank inequalities (finite parameter sample). local_rank.py: 64 actual normalized multi-leaf GF1009 projected-product matrices, full rank; requires numpy. No full tensor determinant or coupled bridge matrix replay; the general geometric proof is analytic in PROOF.md, no Lean and no official submission.
