# Replay

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Earlier certificate stages and the base submission core are in the
same parent paper directory, pinned at cbe87b9b270cd28f06cf85135ab0e0369c1d7132.

    sha256sum -c SHA256SUMS
    python3 replay.py --plan
    python3 replay.py --check-data
    python3 replay.py --entry KnownShortWave7 --mathlib /path/to/mathlib
    python3 replay.py --entry KnownFiniteWave7 --mathlib /path/to/mathlib
    python3 replay.py --entry SubmissionWave7 --mathlib /path/to/mathlib

Plan and hash checks generate no proof. The new Lean modules were
checked against previously verified dependencies; a clean replay of
the whole multi-wave graph is not asserted. Finite input generation
is untrusted: all required rank identities are checked by Lean.
