#!/usr/bin/env bash
# Invocation from restored project workspace:
# refresh-frontier.sh output_dir pins.json standard_path.txt prior_header_1 prior_header_2 ...
# Exact historical update candidates are receipt-validated by seal-dispatch.py.
# The selector rejects incorrect historical object hashes explicitly.
set -euo pipefail
[[ $# -ge 4 ]]
O=$1; P=$2; S=$3; shift 3
mkdir "$O"
A="$(dirname "$(realpath "$0")")/../Operations/accepted-paths.local"
T="$PWD/h3-toolchain-0330"
python3 - "$A" > "$O/NEW-OBJECTS.local" <<'PY'
from pathlib import Path
import hashlib,sys
for r in Path(sys.argv[1]).read_text().splitlines():
    p=Path(r)
    for line in p.read_text().splitlines():
        sha,n=line.split(maxsplit=1)
        f=p.parent/n
        with f.open('rb') as h:
            if hashlib.file_digest(h,'sha256').hexdigest()!=sha: raise RuntimeError(f)
        if f.suffix=='.olean': print(f.resolve())
PY
flock -E75 -w120 "$T/h3-lean.lock" bash -c 'awk '\''/^MemAvailable:/{exit ($2<4450000)}'\'' /proc/meminfo &&
  timeout 22 "$1" -j1 -M3350 -DwarningAsError=true --run "$2" "$3"' bash \
  "$T/lean-4.33.1-linux/bin/lean" "$PWD/h3-publish-0412/OfficialScope/InspectHeader.lean" \
  "$O/NEW-OBJECTS.local" > "$O/NEW-HEADERS.local"
! grep -q $'\tERROR\t' "$O/NEW-HEADERS.local"
HA=(); for p in "$@" "$O/NEW-HEADERS.local"; do HA+=(--headers "$p"); done
for n in P37 P38; do
  rr=(OfficialD2AfterG290203)
  [[ "$n" == P37 ]] || rr+=(GF5ShardF42772Grid)
  python3 h3-publish-0857/OfficialReplay/plan_official_imports.py "${HA[@]}" --stdlib-path "$S" --pins "$P" \
    --inventory "$O/$n-SELECTED.tsv" --frontier "$O/$n-FRONTIER.tsv" "${rr[@]}" 2> "$O/$n-selector.err.log" | tee "$O/$n-summary.log"
done
