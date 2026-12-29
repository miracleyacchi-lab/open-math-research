#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root828 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS838;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root828.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER838"
./check "${mods[@]}"
sha256sum -c --quiet Root838.PASS
