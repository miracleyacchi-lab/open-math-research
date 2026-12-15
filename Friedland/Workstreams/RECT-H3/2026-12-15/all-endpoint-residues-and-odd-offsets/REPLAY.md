# Replay and distinctions

Run `sha256sum -c SHA256SUMS`, then `python3 resonance.py`, `python3 weighted_hall.py`, `python3 weighted_literal.py` and `python3 opposite.py`. Two scripts use NumPy. The first is reduced source/receiver matrix arithmetic; weighted_hall and opposite are only finite arithmetic/flow checks. weighted_literal performs finite exact ranks of actual three-arm tangent matrices. Mathematical universal proofs are in the Markdown manuscripts. No Lean or external acceptance is claimed.

Run `python3 odd.py` for 48,065 additional exact allocation checks. This is not a rank sweep.

`python3 full_endpoint_replay.py` independently checks the exact normalized two-block coefficient elimination, including lower polynomial lifts, upper quotient lifts, and the full cross-map between reduced kernel and cokernel. Its 39 matrix pairs (all residues at a=6,…,11) give total Hom rank 480. These are finite reduced matrix witnesses, not literal full-tensor checks or the source of the general proof.
