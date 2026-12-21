#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
mkdir -p Verified Pending
objs=(); : > ACCEPTED-SHA256SUMS
for src in D8Coord*1522.lean D8ArmFibers1522.lean; do
 n=${src%.lean}
 if [[ -s log/$n.accepted ]] && sha256sum -c --quiet "log/$n.accepted"; then
   cat "log/$n.accepted" >> ACCEPTED-SHA256SUMS
   objs+=("obj/$n.olean")
   printf '%s\n' "$src" >> Verified/.list
 else
   printf '%s\n' "$src" >> Pending/.list
 fi
done
if (("${#objs[@]}")); then
 tar --sort=name --mtime=@0 --owner=0 --group=0 -czf Verified/AcceptedObjects.tar.gz "${objs[@]}"
 (cd Verified; sha256sum AcceptedObjects.tar.gz > OBJECTS-SHA256)
fi
if [[ -f Verified/.list ]]; then mv Verified/.list Verified/SOURCES; fi
if [[ -f Pending/.list ]]; then mv Pending/.list Pending/SOURCES; fi
sha256sum D8Coord*1522.lean D8ArmFibers1522.lean generate*.py combine_blocks.py split_kernel.py metrics.py replay.sh freeze.sh > SOURCE-SHA256
