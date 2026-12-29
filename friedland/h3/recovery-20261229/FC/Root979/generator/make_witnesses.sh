#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
src="${1:-$dir/../source}"
src=$(cd "$src"; pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
cp "$dir/"{core.hh,range.hh,compare.cpp,lines.cpp,low.cpp,runDP.cpp,attach.py,dpgen.py,lowgen.py,make955.py,mkrare.py,head,lowpart} .
for m in lines runDP low compare; do
  g++ -std=c++17 -O3 "$m.cpp" -o "$m"
done
./lines
./runDP
./low
./compare <late >after
sed '/^def extra :/,$d' "$src/FC959.lean" |sed '$d' > FC959.lean
python3 dpgen.py
python3 make955.py
python3 lowgen.py
python3 mkrare.py
python3 attach.py
for f in *.lean; do cmp "$f" "$src/$f";done
sha256sum -c --quiet "$dir/intermediate.sha256"
python3 "$dir/certificate_audit.py" > audit.log
cmp audit.log "$dir/audit.log"
echo 'OK reproducible Lean certificates, tables and bands'
