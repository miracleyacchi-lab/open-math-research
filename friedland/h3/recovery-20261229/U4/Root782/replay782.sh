#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Range772 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS782;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Range772.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER782"
./check "${mods[@]}"
sha256sum -c --quiet Root782.PASS
