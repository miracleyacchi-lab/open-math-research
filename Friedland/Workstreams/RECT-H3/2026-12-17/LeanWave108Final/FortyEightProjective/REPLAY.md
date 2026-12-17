# Replay of the local projective contact lemmas

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The 20 archived module sources are from 53cb39adbdab13938d59043c48fdb7ce2bc1578b;
the seven intervening MixedContact modules were compared byte for byte with
86cd1d6d2bfbe1615c1a56158f9cbf3895c25bd0. In particular the earlier
FortyEightConormal replay's MIXED directory is **assembled** from three
files at LeanWave107/Contact and one at LeanWave107Geometry/Contact,
not a single source directory in that Git tree. This recipe handles the split
directly. Do not modify the archived modules.

With a checkout containing the pinned sources, compiler on PATH and
Mathlib with dependency packages on LEAN_PATH, from this packet directory:

```bash
set -eu
BASE=$(git rev-parse --show-toplevel)
HERE=$PWD
S="$BASE/Friedland/Workstreams/RECT-H3"
SRC="$S/2026-12-16/paper/LeanWave39/LongPencil/Sources"
Q="$S/2026-12-17"
sha256sum -c SHA256SUMS
(cd "$BASE" && sha256sum -c "$HERE/LEAN_INPUTS.sha256" "$HERE/MIXED_INPUTS.sha256")
python3 "$Q/LeanWave108/FortyEightConormal/check_display.py" "$SRC"
OUT=$(mktemp -d)
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r m; do
  case "$m" in
    MixedContactSeparation|MixedContactExposure|MixedContactSelection) dir="$Q/LeanWave107/Contact" ;;
    MixedContactTriple) dir="$Q/LeanWave107Geometry/Contact" ;;
    MixedContactConormal|MixedContactHessian|MixedContactLocal) dir="$Q/LeanWave108/FortyEightConormal" ;;
    MixedContactScales|MixedContactProjective) dir="$HERE" ;;
    *) dir="$SRC" ;;
  esac
  (cd "$dir" && lean -j1 -M3350 -DwarningAsError=true -o "$OUT/$m.olean" "$m.lean")
done < BUILD_ORDER
for m in MixedContactScales MixedContactProjective; do leanchecker -v "$m"; done
```

This clean recipe is for reconstruction. The developmental run reused built imports,
only recompiling the two new modules under the shared lock. Per-process time and RSS
are in the logs, excluding queue time. The replay checks the new declarations against
the imported environment, not an external kernel, a fresh replay of Mathlib, or the
official checker.

New modules only: compiler 6.603 s / 2,449,736 KiB max RSS, leanchecker
5.054 s / 2,131,412 KiB max RSS. Printed axioms are propext,
Classical.choice and Quot.sound only.
