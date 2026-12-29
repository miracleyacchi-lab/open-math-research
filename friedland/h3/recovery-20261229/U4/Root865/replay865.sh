#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root856 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS865;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root856.PASS
cp "$src"/work/*.lean .
cp "$src"/work/unit .
read -r -a mods < "$src/ORDER865"
./unit "${mods[@]}"
sha256sum -c --quiet Root865.PASS
