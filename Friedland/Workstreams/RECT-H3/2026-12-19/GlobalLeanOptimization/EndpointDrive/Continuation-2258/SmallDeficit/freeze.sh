#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
mkdir -p Verified Pending
: > Verified/SOURCES
: > Pending/SOURCES
: > ACCEPTED-SHA256SUMS
o=()
for f in *.lean; do
 n=${f%.lean}
 if [[ -s log/$n.accepted ]]; then
   sha256sum -c --quiet "log/$n.accepted"
   printf '%s\n' "$f" >> Verified/SOURCES
   cat "log/$n.accepted" >> ACCEPTED-SHA256SUMS
   o+=("obj/$n.olean")
 else printf '%s\n' "$f" >> Pending/SOURCES; fi
done
tar --sort=name --mtime=@0 --owner=0 --group=0 -czf Verified/AcceptedObjects.tar.gz "${o[@]}"
(cd Verified; sha256sum AcceptedObjects.tar.gz > OBJECTS-SHA256)
sha256sum ./*.lean ./*.py ./*.sh ./*.md V18-PINS SAME-BAND-M2-NUMERIC.json > SOURCE-SHA256
python3 metrics.py > METRICS.json
