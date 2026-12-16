# Odd diagonal stabilization

Import order for package-local builds (using the same Target and ShortEven environment):
OddShared, OddJoint, OddGlue, OddParam, OddPair, OddCore, OddOld,
OddWitness, OddStep, OddFinal. Modules contain kernel proofs, not
computed rank certificates. The two types of simultaneous rank tests
use polynomial determinants and produce actual factors and velocities.

The full diagonal target is `RectangularH3.ShortJoint.diagonal_all`:
for every a,b≥3 and c=a+b−2, the exact bounded-grid condition with
r=ceil(abc/(a+b+c−2)) holds. The odd part uses the stabilized actual
tangent witness `odd_step`, not finite test exceptions. This closes
the diagonal boundary only; other H3 ranges are untouched.
