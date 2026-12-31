#!/bin/bash
# chkb.sh Module firstdir
m=$1; first=$2
cd /home/claude/u2work/auto
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
export LEAN_PATH="/home/claude/u2work/auto:$first:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
s=$(date +%s)
leanchecker -v $m > $m.kernel 2>&1; rc=$?
ok=no; grep -Fxq "replaying $m" $m.kernel && ok=yes
bad=no; grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' $m.kernel && bad=yes
echo "$m kernel rc=$rc replaying=$ok bad=$bad secs=$(( $(date +%s)-s ))" | tee -a check.times
