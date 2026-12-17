# Stationary Fourier: actual local minors glue on the same marked tuple

These modules do not assume independent quotient planes for different
batches. They keep the existing literal Marks, all R pair radials,
and disjoint third-coordinate slices. Batch ownership and slice
membership are fixed functions into the same finite index type.
No ordered allocation algorithm, one-batch Fourier witness,
or all-H3 result is proved here.

- **FourierCommon129** proves finite-product principal intersection in
  the same polynomial coordinates. Its support substitution zeros only
  off-batch third coordinates and preserves the literal allRadials
  quotient. A polynomial must have a witness *after* this restriction;
  nonzero on unrestricted variables alone is not taken as sufficient.
- **FourierBlock129** checks the exact support-restricted finite sum in
  each slice, and derives injectivity of the real codedSecond map from
  injectivity of the local blocks at the same tuple.
- **FourierPhysical129** expresses a quotient second arm with one
  marked coordinate zero, using the own radial. Each residual zero
  quotient equation is lifted through the span of *all* R radials,
  with a separate coefficient list for each third slice.
- **FourierLiteral129** proves the row-by-row expansion of the actual
  rawJac submatrix. A nonzero full-column minor implies the raw
  relation test, with genuine pure-second columns and R radial copies
  in every slice.
- **FourierActual129** combines each literal minor with its genuine
  coordinate chart, intersects the tests on one raw tuple, and gives
  a single actual tuple at which codedSecond is injective. The result
  is principal in the common input variables *with the deterministic
  support restriction*, and existential as a tuple of actual
  unconstrained mark coordinates. No unrestricted principal minor is
  claimed in this Lean packet. The first-nonstationary lambda/lift is
  the existing checked MixedContactStationary theorem on that same
  tuple and same true relation.

The exact unresolved input is, for each fixed batch, a witness where
its own literal chart minor is nonzero following support restriction.
In the paper this comes from the capacity-sized two-conic/Fourier
construction, deletion of virtual directions and choice of the
(R)-radial family. This packet neither proves that input nor replays
a substitute finite case.

Build and independently replay with the pinned OLean dependencies
through `./run.sh FourierCommon129 FourierBlock129 FourierPhysical129
FourierLiteral129 FourierActual129`. The shared lock, one Lean worker,
memory threshold and timeouts are applied by the wrapper. Checks are
new-module checks, not an official checker or submission.
