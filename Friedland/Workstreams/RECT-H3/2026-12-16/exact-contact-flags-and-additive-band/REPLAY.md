# Replay

    sha256sum -c SHA256SUMS
    python3 check_flag_identities.py | diff -u check_flag_identities.log -
    python3 check_near_diagonal.py | diff -u check_near_diagonal.log -

The script checks exact polynomial rewrites of the two flag cases. These are arithmetic checks, not numerical rank tests or evidence of general tangent rank. For the geometry, start with EXACT_CONTACT_FLAG.md and verify the symmetry of both sets of maps (outside coefficient projections and projected second marks). In ADDITIVE_BAND.md verify the simultaneous quotient realization imported from MATCHED_GRAPHS.md and verify that unused rows are filled by genuine radial products, not independent arbitrary matrix rows. The outer-code lower bound must quantify over every full-spark code, including when code and geometric marks are dependent.

The proofs were circulated for independent checks. No Lean submission or official checker was run.

The near-diagonal test checks only the stated exact demands and integer allocations in a finite window; the signed routing and actual determinant coefficient in NEAR_DIAGONAL.md are proved for every allowed parameter in that theorem.
