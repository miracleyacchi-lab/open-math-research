#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root816 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS821;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root816.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER821"
./check "${mods[@]}"
sha256sum -c --quiet Root821.PASS
