#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root821 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS828;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root821.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER828"
./check "${mods[@]}"
sha256sum -c --quiet Root828.PASS
