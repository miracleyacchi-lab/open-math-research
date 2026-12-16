# Checked multislot Fourier and literal terminal capsule

Toolchain: Lean 4.33.1; the pinned project cache and Mathlib used
for the numerical prototype capsules are required. From this directory:

    ./replay.sh CyclicMultiBlock24 CyclicRootFacts24
    ./replay.sh OrbitGridNinePair24 OrbitGrid7_70_72

The first command checks the generic shared-character reduction,
Vandermonde surjectivity, and small certified modular root orders.
The second checks the literal grid theorems for (9,63,65),
(9,85,88), and (7,70,72). For the last use the GF(241) one-slot
147-row prototype, not the earlier two-slot GF(61) candidate.

External project interfaces: MultiBlockSlice23, PrototypeSolve24,
MultiBlockGrid24, ProjectedTangent, and their existing imports.
Required independent literal arithmetic buffers: OrbitField9_63_65,
OrbitField9_85_88 and OrbitField7_70_72. Those numerical source
capsules are assembled separately, not duplicated here.

Every terminal's recorded run was -j1 -M3500 -DwarningAsError=true
under live machine memory guards (start MemAvailable at least
4,800,000 KiB; abort twice below 1,100,000 KiB); one process at a
time. The supplied replay alternatively takes the shared heavy
lock and sets a 35-second process timeout per module.
All audited literal terminal theorems use only propext,
Classical.choice, and Quot.sound, with no sorry.
