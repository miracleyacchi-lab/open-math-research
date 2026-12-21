#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; i=${2:-60}; end=${3:-120}
S=$(dirname "$(realpath "$0")")
frozen="$B/h3-publish-1854/BAND"
origin="$B/h3-publish-1703/BAND"
now_or_exit() {
 if [[ -f "$S/CHECKPOINT-CUTOFF" ]] && [[ "$(date +%s)" -ge "$(cat "$S/CHECKPOINT-CUTOFF")" ]]; then exit 4; fi
}
for ((r=i;r<end;r+=2)); do
 for ((b=0;b<12;b+=6)); do
  now_or_exit
  n="BandFolded${r}To$((r+2))Mark${b}To$((b+6))1703"
  if [[ -s "$frozen/log/$n.accepted" && -s "$frozen/log/${n}Entry.accepted" ]]; then
    (cd "$frozen"; sha256sum -c --quiet "log/$n.accepted" "log/${n}Entry.accepted")
    continue
  fi
  for m in "$n" "${n}Entry" "BandRows${r}To$((r+2))1703"; do
    [[ -f "$S/$m.lean" ]] || cp "$origin/$m.lean" "$S/"
  done
  if [[ -s "$S/log/$n.accepted" && -s "$S/log/${n}Entry.accepted" ]]; then
    (cd "$S"; sha256sum -c --quiet "log/$n.accepted" "log/${n}Entry.accepted")
    continue
  fi
  rc=0; bash "$S/replay.sh" "$B" "$n" "${n}Entry" || rc=$?
  if [[ "$rc" != 0 ]]; then
    [[ "$rc" != 4 ]] || exit 4
    # A shared 41-second lease may end after accepting arithmetic; do not rerun it.
    if [[ -s "$S/log/$n.accepted" && ! -s "$S/log/${n}Entry.accepted" && "$rc" == 124 ]]; then
      now_or_exit
      if [[ "$b" == 6 ]]; then
        bash "$S/replay.sh" "$B" "${n}Entry" "BandRows${r}To$((r+2))1703"
      else
        bash "$S/replay.sh" "$B" "${n}Entry"
      fi
    else
      exit "$rc"
    fi
  fi
 done
done
