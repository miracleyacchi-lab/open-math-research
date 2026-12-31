#!/bin/bash
prof=$1; m=$2
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$PWD:/home/claude/u2work/build6:/home/claude/u2work/build:/home/claude/u2work/build3:/home/claude/u2work/g01:$(cat /home/claude/u2work/lp_$prof.txt)"
export MIMALLOC_PURGE_DELAY=0
ulimit -s 262144
s=$(date +%s)
lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o $m.olean $m.lean > $m.log 2>&1
rc=$?
echo "$m rc=$rc secs=$(( $(date +%s)-s ))" | tee -a build.times
exit $rc
