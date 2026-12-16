# RECT-H3: verified fixed six-row small-seam seed

Data, Checks, and Assemble passed Lean with warnings as errors. The packed computation uses kernel reduction, one common 36-by-36 inverse and twenty-six 10-by-10 inverses over ZMod 1009. Assemble links the checks to the literal integral pure products and axis directions and proves both the complex seed basis determinant and every one of the 26 transverse determinants nonzero. The latter two theorems depend only on propext, Classical.choice, and Quot.sound.

Build in Data → Checks → Assemble order in the existing Lean workspace, each under the same bound. Lift62 and the packed data generator are in LeanWave57. The existing EchoForestBundle40 and EchoForestRead39 modules are unchanged. Checks peaked at 2,583,272 KiB. These theorems verify the fixed seed, not the common deformation, the seam range, or official H3. No separate official checker run is claimed.
