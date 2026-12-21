# D8 terminal window, candidate only (11:16)
Format (13,38,375;437), original BAND seed 1/lag 0. Recover the smallest terminal certificate with:
python3 generate_terminal.py RAW_TRACE D8_STRUCTURE_AND_PIVOTS_JSON STAGE
The generator verifies both file hashes, exact u16le hash of window 61's
49×11 physical matrix, then selects rows (48,0,…,9), uses all eleven cols
and independently checks both inverse products over ZMod 1009. The endpoint
carry shape is (373,374,375,375,3,11,0); the first 3 columns are old carry
coordinates, last 8 are from introduced slice 374. It does not regenerate
or replay any of the 438 source matrices.

BandD8TerminalNumeric1116.lean is a small Lean candidate for this explicit
selected minor's left inverse and zero-kernel. BandD8TerminalApplication1116.lean
is a draft exact terminal hKernel application using the existing
BandD8WindowMatrix1104 and BandCarryAllIntroduced1104. It exposes an
unproven actual readback: every selected row must be the same linear map
from N, fresh and carried B. One may discharge it on 121 coefficient
entries after establishing linearity; portable matrix data alone does not
supply these equalities. The remaining pair, slices and earlier windows are
not proved here. Neither new Lean file was run, and neither may be called K.

To test next, use frozen Band/actual objects as in Replay/D8/verify.sh,
with this stage's obj first, Lean v4.33.1, -j1 -M3350,
-DwarningAsError=true, MemAvailable>=4450000, shared lean.lock; run strict
and then independent leanchecker separately. Compile numeric first, then
application if useful. Do not replay accepted dependencies.
