#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
for k in "$@"; do
  f="R$k.log"
  if [[ -s PairedCatalogBundleR${k}191.olean ]] && grep -q '^kernel exit 0 ' "$f" 2>/dev/null; then continue; fi
  MODULE="PairedCatalogBundleR${k}191" bash run.sh > "$f" 2>&1
done
