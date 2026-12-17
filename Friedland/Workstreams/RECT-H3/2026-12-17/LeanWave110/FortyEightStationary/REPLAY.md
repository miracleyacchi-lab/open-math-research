# Replay

Pinned verified imports come from repository snapshot
2117b20158b2beeddd07840bb55528ef135f343a: earlier sources are identical
to 53cb39adbdab13938d59043c48fdb7ce2bc1578b and 86cd1d6d2bfbe1615c1a56158f9cbf3895c25bd0
as recorded in the predecessor replay. The scales module and its
projective consumer are in distinct directories in this checkout.

From this directory with Lean 4.33.1 on PATH and built Mathlib
0df444a360eaa60ab8c11dca51a86af692955474 and its packages on LEAN_PATH:

```bash
set -eu
BASE=$(git rev-parse --show-toplevel)
HERE=$PWD
sha256sum -c SHA256SUMS
(cd "$BASE" && sha256sum -c "$HERE/LEAN_INPUTS.sha256" "$HERE/MIXED_INPUTS.sha256")
S="$BASE/Friedland/Workstreams/RECT-H3"
SRC="$S/2026-12-16/paper/LeanWave39/LongPencil/Sources"
Q="$S/2026-12-17"
python3 "$Q/LeanWave108/FortyEightConormal/check_display.py" "$SRC"
OUT=$(mktemp -d)
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r m; do
  case "$m" in
    MixedContactSeparation|MixedContactExposure|MixedContactSelection) dir="$Q/LeanWave107/Contact" ;;
    MixedContactTriple) dir="$Q/LeanWave107Geometry/Contact" ;;
    MixedContactConormal|MixedContactHessian|MixedContactLocal) dir="$Q/LeanWave108/FortyEightConormal" ;;
    MixedContactScales) dir="$Q/LeanWave108GeometryTail/FortyEightScales" ;;
    MixedContactProjective) dir="$Q/LeanWave108Final/FortyEightProjective" ;;
    MixedContactStationary) dir="$HERE" ;;
    *) dir="$SRC" ;;
  esac
  (cd "$dir" && lean -j1 -M3350 -DwarningAsError=true -o "$OUT/$m.olean" "$m.lean")
done < BUILD_ORDER
leanchecker -v MixedContactStationary
```

The development run used a verified import cache, so only the last
module was newly compiled and replayed; the loop is for reconstructing
the import environment from source if the matching cache is unavailable.
