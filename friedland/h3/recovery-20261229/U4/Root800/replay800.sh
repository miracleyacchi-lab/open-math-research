#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Quotient788 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS800;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Quotient788.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER800"
./check "${mods[@]}"
sha256sum -c --quiet Root800.PASS
