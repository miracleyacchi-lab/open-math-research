#!/usr/bin/env bash
# Only newly requested chart/peak types. Existing relation-lift/terminal49
# requests explicitly superseded, do not re-read them or previously saved types.
# Execute only in parent-approved memory-safe gap.
set -euo pipefail
W=/workspace/scratch/2ad3bf610b58; D="$W/h3-dot-fb-window"
R="$W/h3-dot-base-recovery/base/v/runtime/bin/lean"
A="$W/h3-dot-base-recovery/base/cache/objects/Actual683.olean"
[ "$(sha256sum "$A" | cut -c1-64)" = 9b63ccd3510feefc7151cf2f102554bbf31bfeb43f23de439f74d2ddf237e70e ]
"$R" -j1 -M1024 --run /tmp/h3-dot-fb-window/RawJoinedTargets.lean "$A" \
  finite_polynomial_images_proper_monomial_count paperGraphFrame1442 paperGraphFrame_injective1442 paperGraphFrame_eq1442 paperLambdaChart1442 paper_cell_open_on_actual_peak0254 \
  paper_actual_t_owner_intersection_open2135 paper_actual_t_owner_intersection_seed2135 paper_same_marked_open_for_all_early_arms > "$D/RawPhysicalChartAndPeakTypes.log"
grep -E '^NAME|^MATCHES' "$D/RawPhysicalChartAndPeakTypes.log"
wc -c "$D/RawPhysicalChartAndPeakTypes.log"
sha256sum "$D/RawPhysicalChartAndPeakTypes.log"
