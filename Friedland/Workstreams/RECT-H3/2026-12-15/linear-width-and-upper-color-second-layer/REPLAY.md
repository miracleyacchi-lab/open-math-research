# Replay

- node verify_seed_bridge.mjs reproduces seed-bridge.log. It enumerates complete finite integer start conditions, with independently proved reductions for all complementary parameter regions. No new finite-dimensional tangent rank is inferred from these arithmetic tests.
- node verify_upper_pencil.js reproduces upper-pencil.log, twelve exact GF checks of actual auxiliary tangent columns. This is local **C** evidence, separate from the polynomial proof of UPPER_PENCIL.md.
- sha256sum -c SHA256SUMS verifies the package bytes.

The full fixed-layer proof uses the two additional M constructions in INTEGRAL_PART_PENCILS.md; they do not depend on finite certificates.

- node verify_linear17_seed_581.mjs reproduces seed-581.log for the complete finite capped range. These are integer start conditions only, not tensor rank checks.
