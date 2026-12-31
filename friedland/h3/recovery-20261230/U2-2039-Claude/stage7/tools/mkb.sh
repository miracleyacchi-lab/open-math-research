#!/bin/bash
# mkb.sh Module firstdir   (firstdir placed first on the path)
m=$1; first=$2
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
export LEAN_PATH="/home/claude/u2work/auto:$first:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
s=$(date +%s)
lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o $m.olean $m.lean > $m.log 2>&1
rc=$?
echo "$m rc=$rc secs=$(( $(date +%s)-s ))" | tee -a build.times
exit $rc
