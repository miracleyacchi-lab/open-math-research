#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root782 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS788;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root782.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER788"
./check "${mods[@]}"
sha256sum -c --quiet Quotient788.PASS
