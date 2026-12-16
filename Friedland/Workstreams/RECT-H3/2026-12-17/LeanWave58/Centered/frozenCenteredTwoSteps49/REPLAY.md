# Replay
Stage the eight exact project sources in the order of LOCAL_CLOSURE.
The terminal source is included; the seven earlier sources come from
the already checked packet and grid layers. Use Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474. No network action or new import
source reconstruction is needed in the original build environment.

    lean -j1 -M3600 -DwarningAsError=true --root=. -o CenteredTwoSteps48.olean CenteredTwoSteps48.lean

Check SHA256SUMS before using the packet. Independent checker replay,
if requested later, is a separate job. The object fingerprint records
the observed cache identity; it is not a rebuild requirement.
