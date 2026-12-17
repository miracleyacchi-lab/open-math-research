# Verified endpoint: the common record reads the actual marked pair tangents

This is the next interface of PROJECTIVE_RECORD §4 and FOLDED_CROSSES §§2–3.
The imported completed radial-numeric packet provides an actual rank-one
product quotient of dimension E and a dense common record. This packet
does not alter any already verified source.

* `gauge_preserves_pair_velocity_set` proves that the common permitted
  invertible gauge fixes the selected column arm and reparametrizes the
  row arm invertibly; its image on each actual pair tangent is exactly
  that tangent. No independently chosen changes are made on common cells.
* `restored_pair_exact` restores selected radial cells by zero and
  extracts each individual pair tangent through its concrete row and
  column labels from the same record. Both inclusions are verified.
* `descended_actual_tangent_record` gives a single actual quotient
  realizing these readings simultaneously for every marked pair.
  It retains surjectivity and the exact outside-plus-selected kernel.

Lean 4.33.1, strict one-worker compilation at 3350 MB and leanchecker
for each module in BUILD_ORDER; only propext, Classical.choice, Quot.sound.
DEPENDENCIES.tsv identifies all pinned source hashes. VERIFY.tsv lists
the measured wall time and max RSS of successful invocations. This is
cached-import kernel replay, not Left to Solve acceptance.

Unclosed: account for generic-defect fibre dimensions with these actual
joint tangent records and the moving flag, then the exact rational
PROJECTIVE_COVER comparison. This packet alone proves neither GridSpan
nor the projective PaperInputs field.
