#!/usr/bin/env bash
# Root only; reads serialized headers, no compiling/replaying target modules.
set -euo pipefail
R=$(pwd -P)
D="$R/h3-scope-1521/agg-387"
OPS="$R/h3-publish-0330/Operations"
BIN="$R/h3-toolchain-0330/lean-4.33.1-linux/bin"
[[ -s "$D/HEADER-TODO.paths" ]]
TMP=$(mktemp "$D/.capture.XXXXXX")
trap 'rm -f -- "$TMP" "$TMP.headers"' EXIT
exec 9>>"$R/h3-toolchain-0330/h3-lean.lock"
flock -E 75 -w 120 9
awk '/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}' /proc/meminfo
printf 'metadata_guard_enter\t%s\n' "$(date +%s.%N)"
python3 "$OPS/process_metrics.py" timeout 22 "$BIN/lean" -j1 -M3350 -DwarningAsError=true --run "$R/h3-publish-0453/Operations/InspectHeader.lean" "$D/HEADER-TODO.paths" > "$TMP"
! grep -q $'\tERROR\t' "$TMP"
grep -E '^wall=[0-9.]+ peakKiB=[0-9]+ exit=0$' "$TMP" | tee -a "$D/HEADER-CAPTURE-METRICS.log"
awk -F '\t' 'NF==3 && ($2=="false" || $2=="true")' "$TMP" > "$TMP.headers"
test "$(wc -l < "$D/HEADER-TODO.paths")" -eq "$(wc -l < "$TMP.headers")"
diff -u <(sort -u "$D/HEADER-TODO.paths") <(cut -f1 "$TMP.headers" | sort -u)
touch "$D/CAPTURED-HEADERS.tsv"
cat "$D/CAPTURED-HEADERS.tsv" "$TMP.headers" | sort -u > "$D/CAPTURED-HEADERS.new"
mv "$D/CAPTURED-HEADERS.new" "$D/CAPTURED-HEADERS.tsv"
printf 'metadata_guard_exit\t%s\n' "$(date +%s.%N)"
