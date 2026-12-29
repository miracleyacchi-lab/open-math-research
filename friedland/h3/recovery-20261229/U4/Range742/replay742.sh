#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export B=$(cd "${1:?Core738 working directory}" && pwd)
(cd "$src";sha256sum -c --quiet SHA256SUMS742;cd work;sha256sum -c --quiet *.PASS)
cd "$B/work"
sha256sum -c --quiet Core738.PASS
cp "$src"/work/*.lean .
read -r -a mods < "$src/ORDER742"
./check "${mods[@]}"
sha256sum -c --quiet Bounds742.PASS
