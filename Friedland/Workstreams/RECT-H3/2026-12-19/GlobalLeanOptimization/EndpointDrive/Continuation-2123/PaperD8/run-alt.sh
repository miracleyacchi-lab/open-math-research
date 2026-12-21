#!/usr/bin/env bash
set -euo pipefail
B=${1:?root}
cd "$(dirname "$(realpath "$0")")"
[[ -s log/D8LinkedAlt02123.accepted ]] || exit 3
for ids in '1 2' '3 4' '5 6' '7'; do
 a=(); for i in $ids; do a+=(D8LinkedAlt${i}2123); done
 rc=0
 for tr in 1 2; do
   if bash replay.sh "$B" "${a[@]}"; then rc=0; break; else rc=$?; fi
   if [[ "$rc" = 124 && "${#a[@]}" = 2 && -s log/${a[0]}.accepted ]]; then
     out=diagnostics/alt-tail-timeout-$(date +%s); mkdir -p "$out"
     for f in log/"${a[1]}".{strict,kernel,mem};do [[ ! -f "$f" ]] || cp "$f" "$out/";done
     a=("${a[1]}")
   elif [[ "$rc" != 75 ]]; then exit "$rc"
   fi
 done
 (( rc==0 )) || exit "$rc"
done
bash replay.sh "$B" D8LinkedAltDone2123
