# Replay

Run `node check.js` and compare with `check.log`. The script uses exact integer arithmetic modulo 1009. It first checks the normalized A/B/difference spans, then independently builds the actual rank-one tensor tangent arms at nonzero perturbations. The actual radial AB span has rank R=77; quotienting its product with the third axis leaves 11 independent 168-dimensional blocks. The actual tangent rank is 4389. The seed is fixed and no retries are used. This finite control is separate from the general proof. Verify data integrity with `sha256sum -c SHA256SUMS`.
