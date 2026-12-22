#!/usr/bin/env bash
# Must be run from the prepared workspace root under the shared guard.
# This refuses an incomplete graph before invoking theorem elaboration.
set -euo pipefail
[[ $# -ge 2 ]] || { echo "run-closed.sh NEW_OUTPUT_DIRECTORY BASE_HEADERS [OVERLAY_HEADERS...]" >&2; exit 2; }
R=$PWD
D=$(dirname "$(realpath "$0")")
T="$R/h3-toolchain-0330"
out=$(realpath -m "$1"); shift
bash "$D/snapshot.sh" "$out" "$@"
if [[ $(wc -l < "$out/P38-FRONTIER.tsv") != 1 ]]; then
    echo 'P38 not attempted: incomplete or ambiguous historical research closure.' >&2
    exit 3
fi
M=OfficialD242772AfterP370203
test "$(sha256sum "$D/$M.lean" | cut -d' ' -f1)" = 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2
args=(); for x; do args+=(--headers "$x"); done
python3 "$D/plan_official_imports.py" "${args[@]}" --stdlib-path "$out/StandardPath" \
  --pins "$out/Pins.json" --inventory "$out/P38-MATERIALIZED.tsv" --frontier "$out/P38-MATERIALIZED-FRONTIER.tsv" \
  --link-closed "$out/research-closure" OfficialD2AfterG290203 GF5ShardF42772Grid
cmp "$out/P38-SELECTED.tsv" "$out/P38-MATERIALIZED.tsv"
python3 - "$out/research-closure" "$out/P38-MATERIALIZED.tsv" <<'PY'
import csv, hashlib, pathlib, sys
root=pathlib.Path(sys.argv[1])
for m in csv.DictReader(open(sys.argv[2]),delimiter='\t'):
    if m['kind']!='research': continue
    p=root.joinpath(*m['module'].split('.')).with_suffix('.olean')
    assert p.is_symlink(),p
    b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==m['olean_sha256'],p
    # Replace the temporary selection symlink with a fresh immutable-by-policy
    # local copy; source producer directories are never written to.
    p.unlink()
    with p.open('xb') as f: f.write(b)
PY
cp "$D/$M.lean" "$D/$M.audit-decls" "$out/"
export H3_LEAN_SHARED_LOCK="$T/h3-lean.lock"
export LEAN_PATH="$out/research-closure:$(cat "$out/StandardPath")"
export LEAN_KERNEL_PATH="$LEAN_PATH"
bash "$R/h3-publish-0330/Operations/guarded_verify.sh" "$T/lean-4.33.1-linux/bin" "$M" "$out"
