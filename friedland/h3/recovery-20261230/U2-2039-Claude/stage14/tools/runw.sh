#!/bin/bash
# run lean file $1 with RSS watchdog (MB) $2, timeout $3
export PATH=$(dirname $(cat /home/claude/fa_partplan/leanb.txt)):$PATH
export LEAN_PATH="$PWD:/home/claude/u2work/build8:/home/claude/u2work/build4:/home/claude/u2work/join:$(cat /home/claude/u2work/lp_small.txt)"
ulimit -s 262144
f=$1; lim=${2:-3500}; to=${3:-600}
lean -j1 $f > ${f%.lean}.out 2> ${f%.lean}.err &
p=$!
s=$(date +%s)
while kill -0 $p 2>/dev/null; do
  rss=$(ps -o rss= -p $p 2>/dev/null | tr -d ' ')
  if [ -n "$rss" ] && [ $rss -gt $((lim*1024)) ]; then kill -9 $p; echo "KILLED rss=${rss}KB"; fi
  if [ $(( $(date +%s)-s )) -gt $to ]; then kill -9 $p; echo "TIMEOUT"; fi
  sleep 1
done
wait $p; echo "rc=$? secs=$(( $(date +%s)-s ))"
