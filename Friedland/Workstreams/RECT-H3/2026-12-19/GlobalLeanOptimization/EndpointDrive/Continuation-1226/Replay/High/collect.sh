#!/bin/bash
set -euo pipefail
P="$(cd "$(dirname "$0")/../.." && pwd)"
D="$P/Replay/High"; Q="$P/Pending/High"; V="$P/Verified/High"
shopt -s nullglob
for receipt in "$D"/log/*.passed-sha256; do
  sha256sum -c --quiet "$receipt"
  m="$(basename "$receipt" .passed-sha256)"
  cp "$Q/$m.lean" "$V/"
done
(cd "$V"; sha256sum ./*.lean > SHA256SUMS)
