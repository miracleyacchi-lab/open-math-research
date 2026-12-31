#!/bin/bash
cd /home/claude/u2work/auto
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
export LEAN_PATH="/home/claude/u2work/auto:/home/claude/u2work/build6:/home/claude/u2work/g01:/home/claude/u2work/build:$(cat /home/claude/u2work/lp_main.txt)"
ulimit -s 262144
for m in "$@"; do
  s=$(date +%s)
  leanchecker -v $m > $m.kernel 2>&1; rc=$?
  ok=no; grep -Fxq "replaying $m" $m.kernel && ok=yes
  bad=no; grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' $m.kernel && bad=yes
  echo "$m kernel rc=$rc replaying=$ok bad=$bad secs=$(( $(date +%s)-s ))" | tee -a check.times
done
echo CHECK DONE
