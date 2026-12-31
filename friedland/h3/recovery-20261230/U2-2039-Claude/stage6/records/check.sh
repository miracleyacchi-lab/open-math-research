#!/bin/bash
cd /home/claude/u2work/build7
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$PWD:/home/claude/u2work/build6:/home/claude/u2work/build:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
for m in "$@"; do
  s=$(date +%s)
  leanchecker -v $m > $m.kernel 2>&1; rc=$?
  ok=no; grep -Fxq "replaying $m" $m.kernel && ok=yes
  bad=no; grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' $m.kernel && bad=yes
  echo "$m kernel rc=$rc replaying=$ok bad=$bad secs=$(( $(date +%s)-s ))" | tee -a check.times
done
echo CHECK DONE
