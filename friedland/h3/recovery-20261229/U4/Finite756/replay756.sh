#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Finite749 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS756;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Finite749.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER756"
./check "${mods[@]}"
sha256sum -c --quiet Finite756.PASS
