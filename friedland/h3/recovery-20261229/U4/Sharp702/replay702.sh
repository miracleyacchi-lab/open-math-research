#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
parent=$(cd "${1:?Paired686 unpacked directory}" && pwd)
export B=${4:?fresh absolute directory}
(cd "$src";sha256sum -c --quiet SHA256SUMS702;cd work;sha256sum -c --quiet *.PASS)
bash "$parent/replay686.sh" "$2" "$3" "$B"
cp "$src"/work/*.lean "$B/work/"
cd "$B/work"
read -r -a mods < "$src/ORDER702"
./check "${mods[@]}"
sha256sum -c --quiet Official702.PASS
