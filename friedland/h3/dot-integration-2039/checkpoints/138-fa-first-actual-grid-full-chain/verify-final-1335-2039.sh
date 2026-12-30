#!/usr/bin/env bash
set -eu
cd /workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
# Parent-owned slot required. Every pre-existing accepted exact module is
# skipped by the strict/K checker, and every separate type audit is skipped
# only when its saved hash manifest still matches. Stop the first new fail.
for m in FA1335ReceiverRowsRecipes2039 FA1335ReceiverLabelMaps2039 FA1335ReceiverPlacedIndex2039 FA1335ReceiverMarks2039 FA1335OrdinaryLabels2039 FA1335PhysicalTransfer2039 FA1335TransferTransport2039 FA1335RecipeMatch2039 FA1335ActualReceiver2039 FA1335ActualGrid2039; do
  bash verify-small-2039.sh "$m"
  test -f "$m.PASS" && sha256sum -c "$m.PASS" >/dev/null || { echo "STOP at first unaccepted module $m"; exit 1; }
  if test -f "Check$m.lean"; then
    bash verify-type-2039.sh "Check$m" || { echo "STOP at first exact type/axiom audit failure $m"; exit 1; }
  fi
done
