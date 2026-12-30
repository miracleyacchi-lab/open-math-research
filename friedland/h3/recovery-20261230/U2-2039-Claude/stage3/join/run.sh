#!/bin/bash
cd /home/claude/u2work/join
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$(cat /home/claude/u2work/lp_small.txt)"
export Y_MAIN="/home/claude/u2work/build3:/home/claude/u2work/build:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
s=$(date +%s)
lean -j1 -Ddebug.skipKernelTC=false --run ClaudeJoinA.lean > ClaudeJoinA.log 2>&1
echo "rc=$? secs=$(( $(date +%s)-s ))" >> ClaudeJoinA.log
