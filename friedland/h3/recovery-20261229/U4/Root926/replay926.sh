#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Root911 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS926;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Root911.PASS
cp "$src"/work/*.lean .
cp "$src"/work/unit .
read -r -a mods < "$src/ORDER926"
./unit "${mods[@]}"
sha256sum -c --quiet Root926.PASS
