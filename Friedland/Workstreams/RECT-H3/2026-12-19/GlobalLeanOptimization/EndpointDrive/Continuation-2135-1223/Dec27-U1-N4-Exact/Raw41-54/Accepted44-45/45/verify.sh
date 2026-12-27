#!/bin/bash
set -euo pipefail
: "${N4_PINNED_PATH:?fixed parent 44 and original P71/Mathlib parents}"; cd "$(dirname "$0")"; sha256sum -c SHA256SUMS >/dev/null; export LEAN_PATH="$PWD:$N4_PINNED_PATH" LEAN_KERNEL_PATH="$PWD:$N4_PINNED_PATH"
lean -j1 -M3500 -DwarningAsError=true Audit.lean
leanchecker -v U1Prime1009OriginalMarkedMinorAtUpTo4096RowsUsesExactPacked32BitRowProductsWithNoCarryDec27
leanchecker -v U1ExactBackwards133By133PhysicalProductPivotFromAllOriginalMarksAtTheTrueN4RawChartDec27
leanchecker -v U1ActualRawMinor133AtTheOriginalFirst041MarksRows000Through006Dec27
leanchecker -v U1ActualRawMinor133AtTheOriginalFirst041MarksRows007Through013Dec27
leanchecker -v U1EveryGenuineProductPivotSuppliesActualFullMarkSurjectivityAndTheExactUnconditionalGaleDimensionAtOriginalMarksDec27
leanchecker -v U1N4TrueOriginalBandedLUPackedRowComputationDec27
leanchecker -v U1N4TrueOriginalBandedLUPackedRow0000Through0007Dec27
