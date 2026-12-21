#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; i=${2:-66}; end=${3:-120}
S=$(dirname "$(realpath "$0")"); cd "$S"
origin=$B/h3-publish-1703/BAND
now_or_exit() {
 if [[ -f CHECKPOINT-CUTOFF ]] && [[ "$(date +%s)" -ge "$(cat CHECKPOINT-CUTOFF)" ]]; then exit 4; fi
}
try() {
 local n=$1 rc=0
 if [[ -s log/${n}Entry.accepted ]]; then sha256sum -c --quiet "log/$n.accepted" "log/${n}Entry.accepted"; return 0; fi
 now_or_exit
 bash replay.sh "$B" "$n" "${n}Entry" || rc=$?
 if [[ $rc == 124 && -s log/$n.accepted && ! -s log/${n}Entry.accepted ]]; then
   now_or_exit; bash replay.sh "$B" "${n}Entry"; return $?
 fi
 return "$rc"
}
for ((r=i;r<end;r+=2)); do
 u=$((r+2)); join="BandRows${r}To${u}1703"
 if [[ -s log/$join.accepted ]]; then sha256sum -c --quiet "log/$join.accepted"; continue; fi
 cp -n "$origin/$join.lean" .
 splits=()
 for l in 0 6; do
   if [[ $r == 96 && $l == 0 ]]; then (cd "$B/h3-publish-2320/BAND"; sha256sum -c --quiet log/BandFolded96To98Mark0To61703.accepted log/BandFolded96To98Mark0To61703Entry.accepted); continue; fi
   h=$((l+6)); n="BandFolded${r}To${u}Mark${l}To${h}1703"
   cp -n "$origin/$n.lean" "$origin/${n}Entry.lean" .
   middle=$((l+3)); n1="BandFolded${r}To${u}Mark${l}To${middle}2342"; n2="BandFolded${r}To${u}Mark${middle}To${h}2342"
   if [[ ! -f $n1.lean ]]; then
      rc=0; try "$n" || rc=$?
      if [[ $rc == 0 ]]; then continue; elif [[ $rc != 124 || -s log/$n.accepted ]]; then exit "$rc"; fi
      python3 tools/split-shard.py "$r" "$l"
   fi
   splits+=("$l")
   try "$n1"; try "$n2"
 done
 if [[ ! -s log/$join.accepted ]]; then
   now_or_exit
   if [[ ${#splits[@]} -gt 0 ]]; then python3 tools/join-shard.py "$r" "${splits[@]}"; fi
   bash replay.sh "$B" "$join"
 fi
done
