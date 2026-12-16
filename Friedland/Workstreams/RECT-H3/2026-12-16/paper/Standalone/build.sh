#!/usr/bin/env bash
# Build in a writable copy of this source directory.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
export H3_SOURCE="$(cd "${H3_SOURCE:?set H3_SOURCE to a separate checked-out frozen proof repository}" && pwd)"
pin=406860f29b06ae98dba887dbedf753496ea0803d
[[ "$(git -C "$H3_SOURCE" rev-parse HEAD)" == "$pin" ]]
git -C "$H3_SOURCE" diff --quiet HEAD -- Friedland
cd "$root"
python3 graph.py
python3 build_appendix.py
mkdir -p renderfinal
cp renderall/appendix.md renderfinal/
python3 html_final.py
cp MAIN.tex renderall/main.tex
tectonic -X compile --keep-logs renderall/main.tex
python3 batch_html.py
python3 paint_vols.py
python3 merge_vols.py
