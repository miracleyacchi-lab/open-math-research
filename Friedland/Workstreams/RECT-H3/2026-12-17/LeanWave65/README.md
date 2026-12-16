# RECT-H3: SIX small-seam guarded record dominance

The checked coefficient and live-basis guards preserve the literal polynomial basis determinant and every nonzero factor in SMALL_SEAM §1.2. The normalized product avoids symbolic reduction of the concrete determinant during type checking. The proof builds the actual common-denominator curves with these guards; PaperDominance57 then ensures no nonzero polynomial vanishes on the resulting scalar records. Builds used unchanged memory guards and standard axioms.

The normalization module identifies any mark-killing map with invertible complement restriction with the checked chart, up to output basis change. The kernel is the span of all 26 independent rows, each explicitly a pure product. This is the scalar marked 6×6 chart only. The lift into the remaining core and global contact-incidence argument, and the official H3 theorem, are not asserted. No official checker run is claimed.
