# Verification and integration notes

- Current starting snapshot: 6c6971e637e7ccc61339e0b47ff33a7be96c4865.
  The earlier width/geometry and allocation files were compared
  byte-for-byte via immutable Git blob identities.
- HIGH_WIDTH proves the actual rank conclusion on the high-layer
  width exit of FORTYEIGHT. The large-residual multiple-owner
  claim is proved separately; it is not the previous full
  two-owner image theorem.
- The endpoint inequalities in HIGH_WIDTH §1 are analytic.
  No full-format or finite-field test was used and no numerical
  cover or Lean target was rerun this round.
- PAPER_INPUTS.sha256 uses full-commit:path labels. To verify in a
  repository containing those immutable commits:
  
      while read -r digest src; do
        got=$(git show "$src" | sha256sum | cut -d' ' -f1)
        test "$digest" = "$got" || exit 1
        printf '%s: OK\n' "$src"
      done < PAPER_INPUTS.sha256

  Then run sha256sum -c SHA256SUMS.
- Inputs remaining on the width route are explicit in ALLOCATIONS:
  actual NEGATIVE_BEYOND two-piece/free-unit template and packing,
  SMALL_Y concentration, MULTICAST/FREE_M cluster budget allocation
  and clean assignment, and the local literal-column/normalization
  argument in the fixed width packet. The numerical implications
  and changed support/exterior geometry have been written out here.
  The mixed, folded, submersion and earlier FORTYEIGHT reductions are
  not closed by this proof.
