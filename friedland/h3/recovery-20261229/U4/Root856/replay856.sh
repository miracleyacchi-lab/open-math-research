#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root838 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS856;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root838.PASS
cp "$src"/work/*.lean .
cp "$src"/work/unit .
read -r -a mods < "$src/ORDER856"
./unit "${mods[@]}"
sha256sum -c --quiet Root856.PASS
