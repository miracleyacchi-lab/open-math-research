#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Close731 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS736;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Close731.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER736"
./check "${mods[@]}"
sha256sum -c --quiet Bounds736.PASS
