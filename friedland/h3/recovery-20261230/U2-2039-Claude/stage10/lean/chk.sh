#!/bin/bash
cd /home/claude/u2work/audit
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$PWD:/home/claude/u2work/join:$(cat /home/claude/u2work/lp_small.txt)"
ulimit -s 262144
s=$(date +%s); leanchecker -v JoinedClaudeAudit > JoinedClaudeAudit.kernel 2>&1; rc=$?
ok=no; grep -Fxq "replaying JoinedClaudeAudit" JoinedClaudeAudit.kernel && ok=yes
bad=no; grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' JoinedClaudeAudit.kernel && bad=yes
echo "JoinedClaudeAudit kernel rc=$rc replaying=$ok bad=$bad secs=$(( $(date +%s)-s ))" | tee check.times
