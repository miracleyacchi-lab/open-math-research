# Replay

Run `sha256sum -c SHA256SUMS`, `python3 check_even.py`, and `python3 check_multichannel.py`. These finite checks verify arithmetic and codimension estimates only. General actual rank is proved in the linked manuscripts.

`python3 reduced_multichannel.py` also checks six exact GF(1009) projective bilinear transitivity witnesses where the one-channel threshold fails, by full spanning in the reported Macaulay bidegrees. This is a reduced local check, not an empirical tensor proof.

`python3 broadcast_replay.py` checks 3,004 exact allocation profiles and seven GF(1009) reduced projected Vandermonde systems, including the `n=3,mu=1` and top-endpoint examples. This is not a full original tensor rank sweep.
