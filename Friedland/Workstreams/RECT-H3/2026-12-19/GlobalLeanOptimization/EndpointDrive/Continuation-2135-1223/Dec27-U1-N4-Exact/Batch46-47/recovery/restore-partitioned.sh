#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS >/dev/null
: "${N4_HISTORY_AND_45_PATH:?original physical parents and previous #44 + #45}"
export LEAN_PATH="$PWD:$N4_HISTORY_AND_45_PATH" LEAN_KERNEL_PATH="$PWD:$N4_HISTORY_AND_45_PATH"
# The original raw-gate history and compressed n4 share declarations under different
# module names; their two independent receivers must not be coimported.
grep -v -E 'U1TheLiteral133RawGateAtTheTrueN4|at_the_unaltered_16_16_32_endpoint' Audit.lean > AuditRaw.lean
grep -E 'U1TheLiteral133RawGateAtTheTrueN4|at_the_unaltered_16_16_32_endpoint' Audit.lean > AuditHistory.lean
lean -j1 -M4200 -DwarningAsError=true AuditRaw.lean
lean -j1 -M4200 -DwarningAsError=true AuditHistory.lean
while read -r _ mod; do leanchecker -v "$mod"; done < <(grep '^import ' Audit.lean)
