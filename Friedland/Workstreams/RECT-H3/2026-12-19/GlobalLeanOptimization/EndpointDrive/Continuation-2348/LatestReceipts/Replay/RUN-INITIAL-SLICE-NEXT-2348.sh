#!/usr/bin/env bash
set -euo pipefail
w=$(cd "$(dirname "$0")" && pwd)
cd "$w"
exec 7>initial-slice-queue.lock
flock -n 7 || { echo 'initial slice worker already active'; exit 0; }
# Replay only dedicated unaccepted initial-slice modules, never original rows.
for m in BandWindow0InitialSlice0Row1 BandWindow0InitialSlice1Row0 BandWindow0InitialSlice2Row0; do
  if [[ -f "pending-accepted/$m" ]]; then
    sha256sum -c --status "pending-accepted/$m"
    continue
  fi
  echo "starting $m"
  bash replay.sh "$m"
  sha256sum "src/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "pending-accepted/$m"
  sha256sum -c --status "pending-accepted/$m"
  echo "$m strict + independent kernel"
done
