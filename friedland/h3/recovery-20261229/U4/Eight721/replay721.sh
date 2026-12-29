#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Seven709 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS721;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Seven709.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER721"
./check "${mods[@]}"
sha256sum -c --quiet Eight721.PASS
