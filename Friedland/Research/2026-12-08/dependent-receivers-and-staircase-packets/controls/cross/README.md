# Small actual cross certificates and packet replay

`PROOF.md` gives all sparse integer factors and hand eliminations.
`verify_cross.py` forms the literal full column matrices and checks
their exact determinants and every column prefix over Q.

| Dimensions A,B,C | A-only probe count | Full determinant | Whole-probe prefix ranks |
|---|---:|---:|---|
| 3,3,3 | 3 | -1 | 18,21,24,27 |
| 3,3,2 | 1 | -4 | 15,18 |
| 3,2,2 | 0 | -1 | 12 |

Reproduce the three focused controls with

```bash
python3 verify_cross.py
```

The factors are a hand construction with no seed or search. They
provide base certificates, with no claim of a new general theorem.

`packet_replay/` contains byte-preserved copies of the frozen packet
capacity implementation and verifier, executed in an isolated process.
Its generated `VERIFICATION.json` is byte-identical to the original
saved result. `PACKET_REPLAY.json` records that comparison and the
matching SHA-256. This is an implementation replay; the separate
paper-proof review remains a distinct source of evidence.

`SOURCE_MANIFEST.json` records the reused packet scripts and the
read-only mathematical context. No repository was edited.
