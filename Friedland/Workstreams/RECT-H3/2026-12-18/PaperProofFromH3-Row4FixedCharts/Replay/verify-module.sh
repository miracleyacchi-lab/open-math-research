#!/usr/bin/env bash
# Set LEAN_PATH to the pinned project's compiled imports and this packet's
# built modules. Use the project's own pinned lean and leanchecker in PATH.
set -euo pipefail
src=${1:?usage: verify-module.sh path/to/Module.lean}
cd -- "$(dirname -- "$src")"
f=$(basename -- "$src")
mod=${f%.lean}
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -j1 -M3350 -DwarningAsError=true -o "$mod.olean" "$f"
leanchecker -v "$mod"
