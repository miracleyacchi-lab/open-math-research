# Odd-order source probe: files and reproduction

2026-12-06 JST.

## Files

| File | Purpose |
|---|---|
| `SOURCE_PROBE.md` | Definitions, exact proofs, prior-result boundaries, target outcome |
| `source_probe.py` | Partial source certificates, order triggers, inherited collisions, phase and no-carry checks |
| `source_probe.json` | Fast exact checks and their counts |
| `source_probe_scan_receipt.json` | Separately preserved output of the finite progression scan |

The script imports no primary audit. Its legacy full-source comparison builder is adapted from this agent's `source_chain_probe.py`; that reuse is explicitly documented. The certificate validator is a new supplier-map implementation. All recorded certificate primes are additionally checked by elementary trial division.

## Fast verification

```bash
python source_probe.py
```

This checks partial source certificates, odd-multiple inheritance, compatible and incompatible root-order pairs, source indices 1 through 40, and the target's partial-abundance filter. It regenerates only the fast JSON and leaves the saved scan receipt untouched.

## Optional scan

```bash
python source_probe.py --scan-k 10000000
```

The scan tests the candidates p=869444k+1 for 1≤k≤10000000 by modular exponentiation. It does not construct or completely factor 2^2173610+1. It writes the scan into a separate `_scan_receipt.json`, with the source-code SHA256, the simultaneously generated fast-result SHA256, the actual command, and the observed output. Renaming the script changes the result filenames consistently.

Recorded script SHA256:
`408c1f5d5c812f707b0f74876a5934551b542905259f57ef5f4530d35b815fc1`.

## Mathematical status

The full source at n=2173610 remains unresolved by this probe. The known partial forest forces a local general-E condition X≥6 and, directly from its abundance, a no-carry partition (1,1,X−2), hence R2(X)≥3. A phase-filter pass is not source admission.

The archived H2 lower bound X≥20 is retained as prior work, whose earlier finite computations were not rerun here. The local X≥6 statement is not a new H2 lower bound. The old H2 implication for a=2s with s odd, R2(X)=2 ⇒ gcd(s,165)=1, is also prior; the direct partition proof supplies R2(X)≥3 without inferring it merely from R2≠2.

The finite scan found no additional prime factor in its stated candidate range. It is not a full factorization, an exclusion of unknown larger roots, or an example of an admitted full source. Nothing here bounds all odd packet indices or proves H2 or Erdős #1052.

Publication note: the saved scan receipt records the original executed script name `odd_order_probe.py`. The published `source_probe.py` is byte-identical; only the filename changed. The saved receipt is preserved unchanged. Running the published script uses its published filename for regenerated outputs.
