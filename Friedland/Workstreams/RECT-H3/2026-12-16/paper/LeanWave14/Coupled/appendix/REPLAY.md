# Wave14 checked lower-row appendix

Compile after the modules in the frozen Wave14 packet, with the same
Lean 4.33.1 and `-M3072 -j1 -DwarningAsError=true` flags:
MatchingBorderedSurj, MatchingLowerRaw, MatchingLowerTilted.

- `bordered_surj`: solve arbitrary joint matrix RHS using onto lower
  rows, onto projected exterior residual, and coverage of the remainder
  by zero-lower donor directions plus ordinary auxiliary directions.
- `lower_raw`: actual lower rows of primalMatrix are exactly the shared
  raw donor vector plus the current receiver's private owner vector and
  its radial vector.
- `lower_tilted`: after applying any given coordinate map T satisfying
  the explicit private-plane and distinguished-radial hypotheses, the
  projected actual lower row is exactly the projection of its shared
  donor vector. In particular private and radial hypotheses are applied
  to the true raw factors. No existence of a chart basis or full
  receiver rank is asserted in this appendix.
