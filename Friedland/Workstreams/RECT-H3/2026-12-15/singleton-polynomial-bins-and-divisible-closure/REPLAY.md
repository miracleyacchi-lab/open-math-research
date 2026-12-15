# Reproduction
Python 3 with numpy; all linear algebra modular, prime 1009. Use the G49 folder as h3_g49; copy pinned G41 folder as sibling h3_g41 and pinned G39 folder as sibling h3_g39 (see DEPENDENCIES; check.py imports G41's helpers). From parent:
    python h3_g49/gate.py
    python h3_g49/bincheck.py
    python h3_g49/check.py
    python h3_g49/poolcheck.py
Compare corresponding logs and literal.json; sha256sum -c SHA256SUMS from G49. Finite experiments do not assert universal graph existence. The mathematical proof is PROOF.md, not the finite scans.
