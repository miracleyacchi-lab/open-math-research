#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}
cd "$(dirname "$(realpath "$0")")"
r=${2:-46}
width=${3:-1}
while (( r<96 )); do
  if [[ -s CHECKPOINT-CUTOFF ]]; then (( $(date +%s) < $(cat CHECKPOINT-CUTOFF) )) || exit 4; fi
  re=$((r+width)); boundary=$((8*(r/8+1))); if ((re>boundary)); then re=$boundary; fi
  m=$(((re+7)/8)); a="D8SmallFoldPrefixR${r}To${re}M${m}1828"
  if [[ ! -f "$a.lean" ]]; then python3 expand-prefix.py "$r" "$re" >> log/prepare.tsv; fi
  rc=0
  for tr in 1 2; do
    if bash replay.sh "$B" "$a" "${a}Entry"; then rc=0; break; else rc=$?; fi
    # Partial exact arithmetic is reused if only the pair's hold expires.
    if [[ "$rc" = 124 && -s log/$a.accepted && ! -s log/${a}Entry.accepted && "$tr" = 1 ]]; then
      d=diagnostics/"timeout-$r-$(date +%s)"
      mkdir -p "$d"
      for f in log/"${a}Entry".{strict,kernel,mem};do [[ ! -f "$f" ]] || cp "$f" "$d/";done
    elif [[ "$rc" != 75 ]]; then exit "$rc"
    fi
  done
  (( rc==0 )) || exit "$rc"
  r=$re
done
