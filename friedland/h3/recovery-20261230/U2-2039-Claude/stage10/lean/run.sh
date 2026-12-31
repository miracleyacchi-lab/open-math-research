#!/bin/bash
cd /home/claude/u2work/audit
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="/home/claude/u2work/join:$(cat /home/claude/u2work/lp_small.txt)"
ulimit -s 262144
lean -j1 -Ddebug.skipKernelTC=false --run Audit.lean /home/claude/arch/u4/flat/Flow738.olean > Audit.log 2>&1
echo "rc=$?" >> Audit.log
