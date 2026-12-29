#!/bin/bash
set -euo pipefail
export B=${3:?fresh absolute working directory required}
delta=$(cd "$1" && pwd)
input=$(cd "$2" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
[[ "$B" = /* && ! -e "$B" ]] || exit 3
(cd "$src" && sha256sum -c --quiet SHA256SUMS686 && cd work && sha256sum -c --quiet *.PASS)
mkdir -p "$B/work"
cd "$B"
ln -s "$delta" pkg
ln -s "$input" input
cp "$src"/{pre.sh,start,env} .
cp "$src"/work/{*.lean,check,compare,paths,guard.py,restore,verifyactual} work/
chmod +x work/check
bash pre.sh
(cd input;awk -F '\t' '$1=="central"{print $4 "  " $2}' ../pkg/FILES.tsv|sha256sum -c --quiet -)
unzip -q input/H3_U4_Parents418.zip -d lane/parents418
(cd lane/parents418;sha256sum -c --quiet SHA256SUMS)
cmp lane/h416/PARENTS.tsv lane/parents418/PARENTS.tsv
UNZIP=-o bash lane/h339/restore-base.sh "$B/input" "$B/lane/lean" quick >boot.log
bash start >start.log 2>&1
cd work
bash restore
bash verifyactual
./check Peak684 Charts685 Avoid686
test -f Avoid686.PASS
