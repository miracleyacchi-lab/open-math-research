# Replay
    python3 check.py
    python3 local_rank.py
    sha256sum -c SHA256SUMS
even_reference.py is the unchanged check.py from the fixed G12 package (blob da75e0cb9b87e1260410bc8f9f4375e8b60d866b). check.py proposes 30,000 candidate formats using deterministic seed 2026121502; 391 genuine H3 odd-band formats, 390 nondivisible, 119 mixed bridges, 85 unmatched small, 69 unmatched t. All four parity classes represented. 24 complete star allocations, including 6 in each parity class, check counts, avoidance of self routing, and all bridge cleanliness. Local rank code requires numpy: 72 successful normalized scalar product matrices over GF1009 with single external donor and direct G13 bridge test (both transposed and untransposed). These are not whole conormal or coupled bridge determinant tests. The proof is analytic for arbitrary parameters in its stated band. No Lean or official accepted proof.
