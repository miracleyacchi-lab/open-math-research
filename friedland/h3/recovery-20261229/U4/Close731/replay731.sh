#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Eight721 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS731;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Eight721.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER731"
./check "${mods[@]}"
sha256sum -c --quiet Close731.PASS
