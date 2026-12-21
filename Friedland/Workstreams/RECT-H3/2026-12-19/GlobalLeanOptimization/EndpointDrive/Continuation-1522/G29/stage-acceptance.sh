#!/usr/bin/env bash
set -euo pipefail
root=$(pwd)
d=h3-publish-1522/G29
S=$d/$1
N=$2
test -f "$S/payload/log/G29Temporal01LActual${N}Joined.accepted"
test -f "$S/payload/log/G29Small01LeftPolyPrefix${N}.accepted"
(cd "$d"; sha256sum -c "$1.tar.gz.sha256")
cp "$S/ACCEPTANCE.tsv" "$d/ACCEPTANCE-$1.tsv"
cp "$S/README.md" "$d/SNAPSHOT-$1.md"
mkdir -p "$d/Final$N"
for m in "G29Temporal01LActual${N}Joined" "G29Small01LeftPolyPrefix${N}"; do
  cp "$S/payload/$m.lean" "$d/Final$N/"
  for suff in accepted strict kernel log kernel.log olean.sha256; do
    [ ! -f "$S/payload/log/$m.$suff" ] || cp "$S/payload/log/$m.$suff" "$d/Final$N/"
  done
done
python h3-publish-1331/G29/PHYSICAL-PREFIX-AUDIT.py "$S" "$N" > "$d/PHYSICAL-PREFIXES-$N.tsv"
