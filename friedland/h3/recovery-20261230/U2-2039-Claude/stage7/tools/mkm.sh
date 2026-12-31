#!/bin/bash
m=$1
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
export LEAN_PATH="/home/claude/u2work/auto:/home/claude/u2work/build6:/home/claude/u2work/g01:/home/claude/u2work/build:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
s=$(date +%s)
lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o $m.olean $m.lean > $m.log 2>&1
rc=$?
echo "$m rc=$rc secs=$(( $(date +%s)-s ))" | tee -a build.times
exit $rc
