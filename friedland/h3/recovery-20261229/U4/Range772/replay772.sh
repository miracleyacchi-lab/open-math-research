#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Lower758 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS772;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Lower758.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER772"
./check "${mods[@]}"
sha256sum -c --quiet Range772.PASS
