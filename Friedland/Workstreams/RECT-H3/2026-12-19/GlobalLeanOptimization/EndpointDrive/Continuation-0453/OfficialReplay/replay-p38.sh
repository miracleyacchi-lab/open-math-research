#!/bin/bash
set -euo pipefail
R=$(pwd)
D="$R/h3-publish-0453/OfficialReplay"
T="$R/h3-toolchain-0330"
M=OfficialD242772AfterP370203
EXPECTED=01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2
test "$(sha256sum "$D/$M.lean" | cut -d' ' -f1)" = "$EXPECTED"
test -s "$D/P38-LEAN-PATH" && test -s "$D/P38-OBJECTS.tsv"
test "$(wc -l < "$D/P38-EXACT-FRONTIER.tsv")" = 1
awk -F '\t' '{printf "%s  %s\n",$2,$4}' "$D/P38-OBJECTS.tsv" | sha256sum -c --quiet
X=$(cat "$D/P38-LEAN-PATH")
export LEAN_PATH="$D:$X" LEAN_KERNEL_PATH="$D:$X" H3_LEAN_SHARED_LOCK="$T/h3-lean.lock"
bash "$R/h3-publish-0330/Operations/guarded_verify.sh" "$T/lean-4.33.1-linux/bin" "$M" "$D"
