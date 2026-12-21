#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
mkdir -p Verified Pending
python3 status-small.py > METRICS.json
python3 metrics.py > METRICS.tsv
: > Verified/SOURCES; : > Pending/SOURCES; : > ACCEPTED-SHA256SUMS
o=()
for f in *.lean; do
 n=${f%.lean}
 if [[ -s log/$n.accepted ]]; then
  sha256sum -c --quiet "log/$n.accepted"
  cat "log/$n.accepted" >> ACCEPTED-SHA256SUMS
  printf '%s\n' "$f" >> Verified/SOURCES
  o+=("obj/$n.olean")
 else
  printf '%s\n' "$f" >> Pending/SOURCES
 fi
done
if (( ${#o[@]} )); then
 tar --sort=name --mtime=@0 --owner=0 --group=0 -czf Verified/AcceptedObjects.tar.gz "${o[@]}"
 (cd Verified; sha256sum AcceptedObjects.tar.gz > OBJECTS-SHA256)
fi
sha256sum ./*.lean ./*.py ./*.sh INPUT-PINS BASE-INPUT-PINS > SOURCE-SHA256
