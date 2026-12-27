#!/bin/bash
set -euo pipefail
: "${N4_PINNED_PATH:?standard pinned Lean/mathlib/P71 parents including #42/true row original}"; cd "$(dirname "$0")"; sha256sum -c SHA256SUMS >/dev/null; export LEAN_PATH="$PWD:$N4_PINNED_PATH" LEAN_KERNEL_PATH="$PWD:$N4_PINNED_PATH"
lean -j1 -M3500 -DwarningAsError=true Audit.lean
leanchecker -v U1OriginalGaleBankHasNoRawInfinityWitnessExceptTheTrueKernelOfTheExplicitMarkedPhysicalRowMapDec27
leanchecker -v U1PhysicalOriginal41By54FullFloorAndRank133OnExplicitMarksToHistoricalHitAndGridDec27
leanchecker -v U1TheOriginalAllMarkAndBothOwnerGaleEquationsAreExactlyTheFlattenedRowsAtTheSameTwoAxesDec27
leanchecker -v U1TwoStageNativeMarkedPolarChartsAndAnActualNonzeroBandedLUMinorSufficeForEveryUnrestrictedOriginalGaleRequestDec27
