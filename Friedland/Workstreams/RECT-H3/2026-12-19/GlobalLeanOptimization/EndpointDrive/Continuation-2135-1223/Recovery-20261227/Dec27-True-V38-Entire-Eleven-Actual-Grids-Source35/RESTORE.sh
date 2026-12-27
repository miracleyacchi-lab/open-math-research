#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --strict --quiet -c SHA256SUMS
: "${H3_ROOT_LEAN_PATH:?restored fixed official v395 and shared Bank89-166 plus their parents}"
export LEAN_PATH="$PWD/mathematics:$H3_ROOT_LEAN_PATH"
lean --root="$PWD/inputs" "$PWD/inputs/AuditOriginalElevenPaid35Dec27.lean"
leanchecker -v ActualElevenLastOriginalU5FullPhysicalGridsDec27
