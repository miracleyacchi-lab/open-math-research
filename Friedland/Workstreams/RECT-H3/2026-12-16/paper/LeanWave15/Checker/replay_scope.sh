#!/usr/bin/env bash
# Verify in an isolated new output directory, with the pinned versions on disk.
# Usage: replay_scope.sh MATHLIB_CHECKOUT FOUNDATIONS_CHECKOUT NEW_OUTPUT_DIR
set -euo pipefail
test "$#" -eq 3
mathlib=$(cd "$1" && pwd)
repo=$(cd "$2" && pwd)
out=$(realpath -m "$3")
here=$(cd "$(dirname "$0")" && pwd)
[[ $(git -C "$mathlib" rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
# The one-line verifier patch changes no checked Lean code.
rev=$(git -C "$repo" rev-parse "${H3_FOUNDATION_REF:-HEAD}^{commit}")
[[ $rev =~ ^(a6a4d5f032a310daa3420020a22accb4b4d7dc91|9445f2db0e73e816ea7a2013cda402fdcaac96ba)$ ]]
mkdir "$out"
mkdir "$out"/{src,olean,logs}
declare -a mods=(Friedland/BoundedGrid Friedland/RectH2/ExactTarget
  Friedland/RectH3/ExactTarget Friedland/RectH3/PlateauProjection Friedland/RectH3/PaperAssembly
  Friedland/GroupedCollisionGlue Friedland/CommonBorderGlue Friedland/TensorBorderGlue
  Friedland/RectH3/TangentBridge Friedland/RectH3/CertificateBridge
  Friedland/RectH3/PrimeTrace Friedland/RectH3/Smoke)
for unit in "${mods[@]}"; do
  name=ResearchVerification/$unit
  mkdir -p "$out/src/$(dirname "$name")"
  git -C "$repo" show "$rev:$name.lean" > "$out/src/$name.lean"
done
case "${H3_FULL_MATHLIB:-0}" in
  0)
    for n in BoundedGrid GroupedCollisionGlue; do
      f="$out/src/ResearchVerification/Friedland/$n.lean"
      [[ $(head -1 "$f") == 'import Mathlib' ]]
      { cat "$here/ScopedSources/$n.imports"; tail -n +2 "$f"; } > "$f.scoped"
      mv "$f.scoped" "$f"
    done
    f="$out/src/ResearchVerification/Friedland/RectH3/PrimeTrace.lean"
    cat "$here/ScopedSources/PrimeTrace.imports" "$f" > "$f.scoped"
    mv "$f.scoped" "$f"
    ;;
  1) ;;
  *) exit 2 ;;
esac
export LEAN_PATH="$out/olean" LEAN_NUM_THREADS=1
cd "$mathlib"
[[ $(lake env lean --version) == 'Lean (version 4.33.1,'* ]]
for unit in "${mods[@]}"; do
  name=ResearchVerification/$unit; key=${unit//\//_}
  mkdir -p "$out/olean/$(dirname "$name")"
  lake env lean -j1 -M3072 -DautoImplicit=false -DwarningAsError=true --root="$out/src" \
    -o "$out/olean/$name.olean" "$out/src/$name.lean" > "$out/logs/$key.compile.log" 2>&1
  if [[ $unit == Friedland/RectH3/* ]]; then
    grep -qE 'depends on axioms:|does not depend on any axioms' "$out/logs/$key.compile.log"
    python3 - "$out/logs/$key.compile.log" <<'AXIOM_AUDIT'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
assert matches or "does not depend on any axioms" in log
for group in matches:
    actual = {a.strip() for a in group.split(",") if a.strip()}
    if not actual <= allowed:
        raise SystemExit("Unexpected axioms: " + str(sorted(actual - allowed)))
AXIOM_AUDIT
    timeout 120 lake env leanchecker "${name//\//.}" > "$out/logs/$key.kernel.log" 2>&1
  fi
done
echo 'Partial foundations replay passed (not unconditional official H3).'
