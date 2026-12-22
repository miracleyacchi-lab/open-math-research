#!/usr/bin/env bash
# Run from the staged workspace root. Arguments must be reviewed .olean paths
# in line lists (for new headers) or existing Lean.readModuleData TSV surfaces.
set -euo pipefail
[[ $# -ge 2 ]] || { echo "snapshot.sh NEW_OUTPUT_DIRECTORY BASE_HEADERS [OVERLAY_HEADERS...]" >&2; exit 2; }
R=$PWD
D=$(dirname "$(realpath "$0")")
T="$R/h3-toolchain-0330"
out=$1; shift
mkdir "$out"
printf '%s\n' "$T/mathlib4/.lake/build/lib/lean:$(cat "$T/LEAN_PATH")" > "$out/StandardPath"
python3 - "$D/OVERRIDES.tsv" "$out/Pins.json" <<'PY'
import json, pathlib, sys
p = {"Coverage":"1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c",
     "OfficialD2AfterG290203":"7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73",
     "Case3aD7FixedRank1031":"a7c984aa460bbd8cd9a534e75cf2c8240f869dbd7ecf58fc9c8b1d0811bf06e3",
     "HigherActualZeroScalarRecordLight1828":"f6830f3854c1a0d956a2270575c65d31dda40b6a38fc1cef6d4c8231d7b06a48"}
for row in pathlib.Path(sys.argv[1]).read_text().splitlines():
    k,v,*_ = row.split("\t")
    if k in p and p[k] != v: raise ValueError(k)
    p[k] = v
pathlib.Path(sys.argv[2]).write_text(json.dumps(p,indent=2,sort_keys=True)+"\n")
PY
args=(); for x; do args+=(--headers "$x"); done
for p in P37 P38; do
    roots=(OfficialD2AfterG290203)
    if [[ "$p" == P38 ]]; then roots+=(GF5ShardF42772Grid); fi
    python3 "$D/plan_official_imports.py" "${args[@]}" --stdlib-path "$out/StandardPath" \
      --pins "$out/Pins.json" --inventory "$out/$p-SELECTED.tsv" --frontier "$out/$p-FRONTIER.tsv" "${roots[@]}" \
      | tee "$out/$p-summary.log"
done
