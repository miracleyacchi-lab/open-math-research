#!/usr/bin/env bash
# Run from the project workspace. Reuse accepted byte receipts without any theorem re-evaluation.
set -euo pipefail
[[ $# -ge 4 ]] || { echo 'usage: snapshot-accepted.sh NEW_OUTPUT BASE_HEADERS PREV_OVERLAY ACCEPTED_RECEIPT ...' >&2; exit 2; }
out=$1; base=$2; prev=$3; shift 3
stage=$(dirname "$out")
inputs="$stage/0922-accepted-object-paths.local"
headers="$stage/0922-accepted-headers.local"
python3 - "$inputs" "$@" <<'PY'
from pathlib import Path
import hashlib, sys
paths=[]
for rf in sys.argv[2:]:
 p=Path(rf)
 rows=p.read_text().splitlines()
 assert len(rows)==4, p
 for line in rows:
  sha, filename=line.split(maxsplit=1)
  rel=Path(filename)
  assert not rel.is_absolute() and '..' not in rel.parts, (p, filename)
  q=p.parent/rel
  with q.open('rb') as f:
   assert hashlib.file_digest(f, 'sha256').hexdigest()==sha, (p, q)
  if q.suffix=='.olean': paths.append(str(q.resolve()))
Path(sys.argv[1]).write_text('\n'.join(sorted(set(paths)))+'\n')
PY
T="$PWD/h3-toolchain-0330"
flock -E75 -w120 "$T/h3-lean.lock" bash -c 'awk '\''/^MemAvailable:/{exit ($2<4450000)}'\'' /proc/meminfo && timeout 22 "$1" -j1 -M3350 -DwarningAsError=true --run "$2" "$3"' bash \
  "$T/lean-4.33.1-linux/bin/lean" "$PWD/h3-publish-0412/OfficialScope/InspectHeader.lean" "$inputs" > "$headers"
test "$(grep -c $'\tERROR\t' "$headers" || true)" = 0
bash "$PWD/h3-publish-0857/OfficialReplay/snapshot.sh" "$out" "$base" "$prev" "$headers"
