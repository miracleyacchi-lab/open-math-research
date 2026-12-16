# Equivalent compact character-certificate sources, (10,154,155)

Generation only. This is **not** a proof-status packet.

The target still has 251 character weights and 126 explicit right inverses.
Weights 0..7 are the original exact modules, weight 8 uses the identical
number terms via FastZip syntax, and weights 9..12 use a transposed right
inverse including every literal row. Later explicit weights use zip
encoding. No character is counted twice. The order is 0..124 and 250.
The 125 remaining weights require the reflection proof. The transposition
uses the exact index i+10*j+1540*k mod 251; the two weight-function
identities must be proved by HybridMix154Weights35, never postulated.
The terminal is not certified merely by running this generator.

## Rebuild sources

1. Obtain the companion short-mix154-tools32 at the digest in BASE_SHA256. Use
   its recipe to generate original candidate sources in directory old/.
   Check them against MIX32_SOURCE_SHA256 before conversion.
2. In the present directory run:

       sha256sum -c SHA256SUMS
       OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 hybrid.py old out zip 0 126
       (cd out && sha256sum -c ../SOURCE_SHA256)

3. Verify the external source hashes in INPUT_SHA256. Use ordinary
   Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
   Compile the layout ZipMix10_154_155W35Layout first, then the generic
   bridge OrbitZipFree35 and concrete HybridMix154Weights35, then the
   arithmetic modules listed in hybrid35.order. HybridMix154Grid35 is
   the separate terminal to compile last. Use the individual Lean
   packets to distinguish verified sources from candidates.
