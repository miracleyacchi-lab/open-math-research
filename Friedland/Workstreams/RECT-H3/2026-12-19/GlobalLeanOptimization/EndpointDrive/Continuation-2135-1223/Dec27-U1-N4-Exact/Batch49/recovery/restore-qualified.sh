#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS >/dev/null
: "${COLD_ORIGINAL_48_46_FIRST200:?fixed original first path}"
: "${COLD_ORIGINAL_47_45_44_AND_RAW:?fixed raw numeric n4 path}"
export LEAN_PATH="$PWD/first:$COLD_ORIGINAL_48_46_FIRST200" LEAN_KERNEL_PATH="$PWD/first:$COLD_ORIGINAL_48_46_FIRST200"
lean -j1 -M4800 -DwarningAsError=true first/Audit-fully-qualified.lean
leanchecker -v U1OnTheEntireNewPerfectGradeRayTheGenuineOriginalW193CurrentSupplyDifferenceIsExactlyItsSingleZeroTermDec27
export LEAN_PATH="$PWD/raw:$COLD_ORIGINAL_47_45_44_AND_RAW" LEAN_KERNEL_PATH="$PWD/raw:$COLD_ORIGINAL_47_45_44_AND_RAW"
lean -j1 -M4800 -DwarningAsError=true raw/Audit-fully-qualified.lean
leanchecker -v U1TheIndependentlyCheckedSparseWordStreamAtEveryRealPivotYieldsEveryEntryOfItsTrueFieldLUProductDec27
leanchecker -v U1ActualRawMinor133AtTheOriginalFirst041MarksRows056Through062Dec27
leanchecker -v U1ActualRawMinor133AtTheOriginalFirst041MarksRows063Through069Dec27
leanchecker -v U1ActualRawMinor133AtTheOriginalFirst041MarksRows070Through076Dec27
