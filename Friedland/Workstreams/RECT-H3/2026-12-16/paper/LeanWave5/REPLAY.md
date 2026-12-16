# Reproduction

See the exact versions and module sources in [Dependencies](DEPENDENCIES.md).
From this directory:
```sh
sha256sum -c SHA256SUMS
python3 verify.py /path/to/pinned-mathlib --only H3WaveFive
python3 verify.py /path/to/pinned-mathlib --only ContactRepeated ContactRecovery OddResidual GaleBlocks KneserSwaps
```
Run individual theorem graphs if working under a time cap. The wrapper builds one process at a time, checks the pinned version, and rejects any warning or unapproved reported axiom.
For the finite witness digest and the same-point benchmark commands see [Finite](Finite/README.md) and [comparison](Finite/benchmark-633/README.md).
Validate any benchmark's proof and reported peak on its particular case; neither benchmark is an upper bound for the full formalization.
