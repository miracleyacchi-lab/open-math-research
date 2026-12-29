#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Sharp702 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS709;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Official702.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER709"
./check "${mods[@]}"
sha256sum -c --quiet Seven709.PASS
