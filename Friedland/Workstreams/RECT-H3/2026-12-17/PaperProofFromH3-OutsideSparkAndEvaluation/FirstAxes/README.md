# SIX_ONE / G49A: actual cycle reindex and two-bin tail kernel

- `SixOneMatrixReindex135` identifies the *literal* polynomial matrix in
  the original coordinates with its cycle-coordinate submatrix. It
  specializes the determinant product to width six and seven additive
  shifts, consuming the verified conjugating equivalences.
- `SixOneShortTail135` computes the actual constant and top coefficient
  of a short polynomial bin as a consequence of the proved degree bound
  for the same H; matches the shared boundary coefficient for two short
  bins; proves zero before 2v in the outgoing cut and zero-outgoing
  injectivity. This includes the closed 2v=ell endpoint.
- `SixOneLongTail135` handles the wrapping short/long case. The outgoing
  index support starts at 2v−ell; zero final cut kills both polynomial
  parameters. No genericity assumption on their coefficients was used.
- `SixOneTailNullity135` gives the explicit linear injection of the
  two-bin solution submodule into the remaining tail coordinates, and its
  finrank bound. Only successfully checked outputs go into the manifest.

The case v=0 has no shared split column. Each separate width-q bin is
handled by the earlier verified short-width zero lemma, rather than
forcing an artificial common-column equality. To use these two-bin results
on actual normalized evaluation kernels, one must still assemble the
common simple-root roster/left-null vector on the reindexed matrix, apply
the verified polynomial-image theorem, and identify the layout's untested
coordinates before reversing the genuine degeneration. No odd-branch,
GridSpan, or official-H3 completion is claimed.
