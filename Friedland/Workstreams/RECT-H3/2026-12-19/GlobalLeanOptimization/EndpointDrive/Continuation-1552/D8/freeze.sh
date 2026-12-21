#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
mkdir -p Verified Pending
objs=(); : > ACCEPTED-SHA256SUMS
: > Verified/SOURCES; : > Pending/SOURCES
for src in D8Arm*1552.lean; do
 n=${src%.lean}
 if [[ -s log/$n.accepted ]] && sha256sum -c --quiet "log/$n.accepted"; then
   cat "log/$n.accepted" >> ACCEPTED-SHA256SUMS
   objs+=("obj/$n.olean")
   printf '%s\n' "$src" >> Verified/SOURCES
 else
   printf '%s\n' "$src" >> Pending/SOURCES
 fi
done
if (("${#objs[@]}")); then
 tar --sort=name --mtime=@0 --owner=0 --group=0 -czf Verified/AcceptedObjects.tar.gz "${objs[@]}"
 (cd Verified; sha256sum AcceptedObjects.tar.gz > OBJECTS-SHA256)
fi
sha256sum D8Arm*1552.lean armgen.py replay.sh run-marks.sh metrics.py freeze.sh > SOURCE-SHA256
