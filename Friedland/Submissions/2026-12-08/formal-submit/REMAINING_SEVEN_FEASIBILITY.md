# Remaining seven-family obligations: read-only feasibility audit

This audit reads the saved sources and certificates only. No Lean process, new certificate generation, source rewrite, or external write was performed. A historical exact-arithmetic success is not Lean kernel acceptance.

## Findings

| Obligation | Saved concrete evidence | Formal work still required |
|---|---|---|
| `s28 : Spans 7 28 28 90` | The deterministic binary-factor recipe is in `research/Friedland/Research/2026-12-01/h1-h2-a3-verified/certify_seven_even_10_28.py` (2,904 bytes). The radix generator is `research/Friedland/Research/legacy/priority_seven/seven-even-square-radix/diagnostics/generate_seven_square_radix.py` (4,228 bytes), with the 21,332-byte `SevenSquareRadix.lean.in` template. The input map records exact verification of all 5,488 inverse images, followed by Lean exit 143 without kernel acceptance. A separate literal GF(5) factor witness exists at `research/Friedland/Research/2026-11-28/tensorrank-update/Tensor_7_28_factors_GF5.json` (11,929 bytes), but that file contains factors, not a right inverse. | A complete accepted finite-rank certificate, then the existing finite-factor-to-complex `Spans` bridge. No complete generated m=28 Lean file or serialized GF(2) global inverse was located in the inspected saved sources. The beginning/middle/end 48-row pilots do not cover all rows. A full naive radix inverse is far over the 512 KiB limit and requires a different representation or a permitted decomposition. |
| `b10 : Border 7 10 2 28 7` | `seven-work/EvenBorder10.lean` contains the factors, complete packed right inverse, quotient data, all numerical checks, and the final complex `exact_even_border` theorem; it is 1,939,196 bytes. The generator is `seven-work/even/generate_even_border_gf11.py` (4,373 bytes), with 19,527-byte head and 5,714-byte tail templates. The actual integer matrix is 308 by 329; the exact mod-11 check covers 94,864 entries. | Reduce source size, obtain complete kernel acceptance of the finite checks and the already-written complex/actual-border bridge, adapt the designated import/target, remove `#print`, and run the official check and axiom audit. The historical run exited 143; the saved evidence does not identify the reason. |
| `b28 : Border 7 28 2 90 7` | The GF(11) generator supports m=28 and the saved replay records all 659,344 entries of the 812 by 829 right-inverse identity. More usefully, a **literal complete GF(3) certificate** is already saved at `research/Friedland/Research/2026-11-28/tensorrank7-exact-growth-certificates/Tensor_7_28_border_F3_certificate.json` (358,431 bytes): all old/new factors plus 812 pairs of bitplanes for the right-inverse columns. `verify_border_7_pure_python.py` (3,303 bytes) independently reconstructs the actual boundary matrix and checks every column. | There is no accepted Lean proof of this complete boundary fact in the inspected sources. The GF(3) route needs a proved bitplane decoder/addition checker, all 812 column checks, finite-field-to-complex transfer, and connection to the exact private `Border`. The mathematical data already exist; the missing part is the Lean checker and its acceptance. |

## b10: source-size feasibility

The current source is already hexadecimal packed data, so simply changing decimal literals to hexadecimal is not a solution. Exact declaration sizes are:

| Array | Bytes | Role |
|---|---:|---|
| `aWords` | 171,123 | 308 integer matrix rows, seven bits per coefficient |
| `bWords` | 96,840 | Right inverse, four bits per coefficient |
| `qWords` | 428,126 | Quotient `(AB-I)/11`, eighteen bits per coefficient |
| `bWide` | 522,149 | The same B coefficients repacked at twenty-two bits |
| `qWide` | 522,681 | The same Q coefficients repacked at twenty-two bits |

The five large arrays occupy 1,740,919 bytes. The remaining source occupies 198,277 bytes. Inspecting all stored Q digits shows their maximum is **639**, so ten bits suffice instead of eighteen.

A concrete source-budget route is to compute A from the saved factors, compute `wideB`/`wideQ` with the already-defined `pack`, reduce the corresponding `bWideEq`/`qWideEq` proofs to definitional identities, and store Q at ten bits. The two current wide-equality proof sections alone occupy 66,406 bytes. Applying these size substitutions to the present text gives approximately **468 KB before the small replacement definitions/proofs**, leaving about 56 KB below 524,288 bytes. This is a static feasibility estimate, not an implemented or verified proof. Computing wide words rather than storing them may increase Lean reduction time and memory; successful completion remains to be demonstrated.

An alternative removes Q and both wide tables and computes Q from the dot products; merely deleting these declarations leaves 466,240 bytes before replacements. It also trades source size for more kernel computation. Neither route adds a mathematical hypothesis, but both require real Lean work.

## b28 and s28 size observations

The GF(3) b28 JSON contains 338,989 hexadecimal characters in its 812 bitplane pairs, plus 6,139 factor coordinates. A straightforward Lean literal representation is approximately 365 KB before checker/bridge code. This offers a plausible one-file source budget; its runtime and proof overhead have not been established.

For s28, the matrix has 5,488 rows and 5,670 columns. A full dense binary right inverse would contain up to 31,116,960 bits; writing the existing generator's three-bit-per-bit radix representation in hexadecimal can require about 23.3 million characters, before checks and bridge code. This is an upper-capacity calculation, not the measured size of an existing generated source. Even ordinary binary-to-hex storage is on the order of 7.8 MB. The small GF(5) factor file does not remove the need to prove its rank in Lean.

## Provenance and status evidence

- Input map: `research/Friedland/Research/legacy/priority_seven/SEVEN_CLOSURE_INPUT_MAP.json`, rows `s28`, `b10`, `b28`.
- Saved exact replay: `research/Friedland/Research/2026-12-01/h1-h2-a3-verified/recovered_even_border_rerun.log`; its final marker explicitly says `EXACT_ARITHMETIC_ONLY_NOT_LEAN_ACCEPTANCE`.
- Original square source commit: `c9fcd554cae957fda9ecafb3617f446e599bd2b6`; run 46199085711, m=28 job 141160240715.
- Original border source commit: `42c1ec950bfca05e9a0ec1a859df74ade1ef2c0e`; run 46198956995, m=10 job 141159671431, m=28 job 141159671185.
- `EvenBorder10.lean` SHA-256: `2546ab5c511652bc5d71053331a67d8d45f94032d92faf950e3966c9fe0b04d7`.
- Literal b28 GF(3) certificate SHA-256: `7e90f138e226203fb4d776848bfaed7f172d939791357956c9ad510b449f82bd`.
- Literal s28 GF(5) factors SHA-256: `2c0ae788c9511ade9d03a19366116a480f68999466336fa0e0a76e36c739e23d`.
- b28 independent verifier SHA-256: `588a3335c84a3023f52127da02158ce70b2703f824ba4340507ae3f698565bcb`.

These three facts must remain explicitly unresolved in any final account unless a later complete Lean check succeeds. This audit does not classify them as proved merely because the arithmetic certificates exist.
