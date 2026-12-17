#!/bin/bash
set -eu
cd /tmp/h3-canonical-recover103
base=/workspace/scratch/2ad3bf610b58/h3-recovery101
export LEAN_PATH="$PWD/obj:$(printf '%s:' "$base/mathlib"/.lake/packages/*/.lake/build/lib/lean "$base/mathlib"/.lake/build/lib/lean)"
export LEAN_NUM_THREADS=1
mkdir -p obj
while IFS= read -r m; do
 [[ -f obj/"$m".olean && obj/"$m".olean -nt src/"$m".lean ]] && continue
 mem=$(awk '$1=="MemAvailable:"{print $2}' /proc/meminfo)
 ((mem>=4450000)) || { echo "memory gate $mem";exit 85; }
 echo "CHECK $m"
 timeout -k2 100 "$base/lean/bin/lean" -M3350 -j1 -DwarningAsError=true --root=src -o obj/"$m".olean src/"$m".lean > logs/"$m".log 2>&1 || { cat logs/"$m".log; exit 1; }
done < ORDER
