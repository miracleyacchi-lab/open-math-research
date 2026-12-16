# G59 hard marks and exact one-pair tuning

Compile the listed modules in this order, with the same pinned
Lean 4.33.1 and Mathlib as the existing RectangularH3 package.
The dependencies preceding these modules are the existing
HardLeakG59 and ContactOpen modules. Use one Lean thread and
-M3072; no external rank computation is involved.

1. CommonHardG59
2. ListOpenG59
3. TuneHardG59
4. ReservedDualG59
5. IndependenceHardG59
6. JointHardMarksG59
7. PairTuneG59
8. HardCountG59

The selected-mark tests use the actual row and transposed Jacobian-style
specialization matrices. All conditions refer to a single vector of old
B factor coordinates. No joint independence of auxiliary subspaces is
assumed; the requisite dimensions are consequences of actual list-rank
events. The intersecting direction realizes the reserved donor coordinate
as a normalized linear functional, and changing one tilt value preserves
both quotients and changes the scalar by a nonzero slope.

Not yet formalized here: full rank of both donor/recipient row systems
as generic rank/kernel or cokernel statements, simultaneous polynomial
nonzero tests of all pairings in the tilt parameters, and lifting that
global hard graph at nonzero eta to the true enlarged Jacobian.
