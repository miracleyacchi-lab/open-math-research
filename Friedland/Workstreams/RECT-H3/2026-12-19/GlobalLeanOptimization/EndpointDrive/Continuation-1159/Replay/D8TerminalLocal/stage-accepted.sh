#!/usr/bin/env bash
set -euo pipefail
D=$(dirname "$(realpath "$0")")
B=${1:?workspace}
V="$B/h3-publish-1159/Verified/D8TerminalLocal"
P="$B/h3-publish-1159/Pending/D8TerminalLocal"
mkdir -p "$V/log" "$P"
names=()
for receipt in "$D"/log/*.accepted; do
  n=$(basename "$receipt" .accepted)
  (cd "$D"; sha256sum -c --quiet "log/$n.accepted")
  cp "$D/$n.lean" "$V/"
  cp "$D/log/$n."{strict,kernel,accepted,mem} "$V/log/"
  names+=("obj/$n.olean")
  rm -f "$P/$n.lean"
done
(cd "$D"; tar --sort=name --mtime='@0' --owner=0 --group=0 -czf "$V/AcceptedObjects.tar.gz" "${names[@]}")
(cd "$V"; sha256sum AcceptedObjects.tar.gz > OBJECTS-SHA256)
