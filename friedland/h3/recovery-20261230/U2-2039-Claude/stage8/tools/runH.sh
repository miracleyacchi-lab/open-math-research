#!/bin/bash
cd /home/claude/u2work/join
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="/home/claude/u2work/join:$(cat /home/claude/u2work/lp_small.txt)"
export Y_MAIN="/home/claude/u2work/auto:/home/claude/u2work/g01:/home/claude/u2work/build:/home/claude/u2work/build6:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
s=$(date +%s)
lean -j1 -Ddebug.skipKernelTC=false --run ClaudeJoinH.lean > ClaudeJoinH.log 2>&1
echo "rc=$? secs=$(( $(date +%s)-s ))" >> ClaudeJoinH.log
