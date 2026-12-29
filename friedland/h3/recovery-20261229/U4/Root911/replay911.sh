#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root903 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS911;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root903.PASS
cp "$src"/work/*.lean .
cp "$src"/work/unit .
read -r -a mods < "$src/ORDER911"
./unit "${mods[@]}"
sha256sum -c --quiet Root911.PASS
