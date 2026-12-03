Friedland tensor-rank research package, 2026-12-01

This package contains mathematical/computer-assisted finite certificates, and
paper-level infinite proofs. It is NOT a complete proof of Friedland's original
conjecture and is NOT official acceptance of new full Lean theorems.

A4/:
  THEOREM.md: explicit binary-seeded all-width 4×m×m tangent-spanning proof.
  verify_certificate.py: exact pure-stdlib GF(2) base matrix and Z[h]
      polynomial certificate D(h)=h^5(h+1)^2.
  finite_regressions.json: GF(101) ranks, widths 3..18.

A8/:
  THEOREM.md: paper-level proof of all 8×m×m widths m>=8.
  finite_certificates_8_to_32.json: 25 explicit binary factor lists.
  verify_finite_fast.py: fast exact GF(2) rank audit for all 25.
  verify_finite_independent.py: independent LSB elimination (widths <=27).
  verify_larger_independent.py: independent reconstructed GF(2) for widths 28..32.
  verify_tail_seeds_borders.py: exact original 8×33 restricted Grid.LocalSpan
      72×74, 8×34 full 9248×9500, GF(11) borders 1088×1108 and 1120×1140.
      Requires NumPy 2.3.5 and Numba 0.65.1.
  cross8_2_8_gf11.json: 8-point exact GF(11) cross witness.

SevenNine/:
  certificates_26_47.json: literal GF(3) factor lists for 22 formats.
  verify_certificate.py: exact pure-stdlib GF(3) rank audit.
  Earlier width 9..25 literal GF(2) certificates were previously published in
  research/friedland-seven-nine-rectangular-strip-20261129.

The computer-assisted argument is: finite-field Jacobian full row rank =>
nonzero integer minor => full complex derivative rank. Infinite A4 and A8
claims additionally use symbolic induction/growth theorems in THEOREM.md.

No official CI/Lean-kernel acceptance of the newly combined A4/A8 all-width
proofs has yet been confirmed.
