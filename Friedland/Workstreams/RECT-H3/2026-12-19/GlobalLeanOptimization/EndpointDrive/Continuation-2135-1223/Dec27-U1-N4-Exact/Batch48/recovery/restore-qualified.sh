#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS >/dev/null
: "${H3_COLD_46_AND_FIRST200_PARENTS:?46 physical dir followed by cold first200 physical parents}"
export LEAN_PATH="$PWD:$H3_COLD_46_AND_FIRST200_PARENTS" LEAN_KERNEL_PATH="$PWD:$H3_COLD_46_AND_FIRST200_PARENTS"
lean -j1 -M4800 -DwarningAsError=true Audit-fully-qualified.lean
leanchecker -v U1EveryPositiveMemberOfTheNewPerfectRayAlreadyPaysTheOldActualTwinAfterTheOtherPhysicalAxisIsReadDec27
leanchecker -v U1TheSameNewInfinitePerfectTrueGridRayMissesEveryPrimeAndEverySupportOfHistorical133AndTheTrueHighPhysical134Dec27
