# Reproducing the exact certificates

The main result and all quantifiers are in `PROOF.md`. These commands check the fixed finite inputs to that proof. They do not replace the Borel argument, the exact core dimension, the arbitrary-dimensional padding, or the parity bridge with a finite scan.

Use Python 3.12 or another Python version supporting arbitrary-precision integers and `pow(x,-1,p)`. The main gadget acceptance and its fully independent rational reconstruction use only the Python standard library. The raw literal-equation control needs NumPy. The separate five-slice one-row certificate and the optional gadget producer use SymPy. Exact installed versions are recorded in `ENVIRONMENT.json`.

Start in this directory. Check the archive before re-running programs that regenerate their result reports:

```bash
python verify_manifest.py
```

## 1. Main fixed certificate acceptance

```bash
python geometry/verify_uniform_gadgets.py
```

This reconstructs the actual integer homogeneous/inhomogeneous coefficient matrices from the factor arrays; checks the given integer kernels and factor annihilators; verifies ranks at primes 1009 and 1013; reconstructs every Cauchy–Binet coefficient; and checks the permanent dominance inequalities and finite prefixes. It imports neither the producer nor SymPy/NumPy.

Expected accepted homogeneous shapes/ranks: `16x13/rank13`, `48x45/rank45`. Each has a three-dimensional left kernel. All four exponent families pass for all integers `s>=6` or `s>=7`, respectively, by the proof printed in the reports.

## 2. Fully independent rational reconstruction

```bash
python audit/reconstruct_uniform_gadgets.py geometry/nu1_uniform_gadget.json geometry/nu3_uniform_gadget.json
```

This reads the literal factors only. It independently rebuilds the rational unscaled head matrices, recomputes a left kernel using reverse-column Fraction elimination, and derives all six actual detector families. It does not accept the producer's stored `H,Q,L,B` or coefficient/cutoff arrays as proof inputs.

Expected output: both `status: pass`. In the first regime every detector's dominance cutoff is 6. In the second, the cutoffs are AA7, BB/CC/BC14, AB/AC15, with every intervening integer exponent checked exactly and matched with a direct determinant.

This command overwrites the corresponding audit result reports. Their input-path metadata can differ from the archived reports because the replay location differs. Run on a copy if an unchanged checksum manifest is desired after replay.

## 3. Raw actual radial/head controls

```bash
python root/verify_literal_uniform.py
```

This program uses NumPy only for modular arrays. It does not use the interpolation functional or the saved producer matrices/kernels. It directly builds the actual radial and mixed-head equations, retaining their core-tail terms, for `u=3,4` in both regimes and both primes 1009,1013.

Expected: eight `RAW_LITERAL_SIX_PLANES_PASS` lines. Homogeneous ranks are 169,289 in the one-mode regime and 255,399 in the three-mode regime. All six augmented tests pass in each configuration, giving 48 exact local tests in total. These are not dense global Jacobian calculations at the large tail widths.

## 4. Separate one-row family theorem

```bash
python audit/verify_small_gadget.py
```

This verifies the fixed `16x15` five-slice certificate for `a=1 mod4,nu=3,gamma=1`, including the exact nonzero minor, its left kernel, the detector polynomial, and permanent positivity for every exponent `s>=4`. It also checks symbolic core-dimension and slack identities. Its theorem is in `audit/A1MOD4_NU3_FAMILY_SPAN.md`.

## 5. Discovery and rejected cases are optional provenance

The proof does not require re-running a random search. Both accepted fixed factor datasets are complete.

`geometry/search_uniform_gadget.py` reproduces the accepted deterministic searches if desired. `geometry/rejected_structured_gadget.py` reproduces the discarded structured first-factor family, whose homogeneous ranks were 41 rather than the necessary 45. Those rejected records are evidence about a failed construction, not negative evidence about the conjecture.

## 6. Mathematical dependencies and formal status

`SOURCE_MANIFEST.json` identifies exact copied parent/dependency bodies and their Git blob and SHA256 hashes. The Borel fixed-point source is cited directly in the proof. The two mathematical audits review the genericity, common-factor and dimension steps that the finite programs cannot establish by themselves.

No local Lean or Lake executable was available. This archive adds no active Lean proof and does not invoke the official checker. Previous successful arithmetic CI concerns the earlier imported arithmetic modules only. The original parent is still open outside the stated uniform tail.
