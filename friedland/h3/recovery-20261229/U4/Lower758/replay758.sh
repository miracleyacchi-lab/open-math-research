#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Finite756 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS758;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Finite756.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER758"
./check "${mods[@]}"
sha256sum -c --quiet Lower758.PASS
