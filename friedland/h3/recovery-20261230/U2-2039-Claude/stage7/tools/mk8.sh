#!/bin/bash
m=$1
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$PWD:/home/claude/u2work/build4:/home/claude/u2work/join:$(cat /home/claude/u2work/lp_small.txt)"
ulimit -s 262144
s=$(date +%s)
lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o $m.olean $m.lean > $m.log 2>&1
rc=$?
echo "$m rc=$rc secs=$(( $(date +%s)-s ))" | tee -a build.times
exit $rc
