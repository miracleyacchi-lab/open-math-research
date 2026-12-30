#!/usr/bin/env bash
set -euo pipefail
# One new exact same-pinned provider raw read, only if parent-approved safe gap.
W=/workspace/scratch/2ad3bf610b58; D="$W/h3-dot-fb-window"
R="$W/h3-dot-base-recovery/base/v/runtime/bin/lean"
A="$W/h3-dot-base-recovery/base/cache/objects/Actual683.olean"
[ "$(sha256sum "$A" | cut -c1-64)" = 9b63ccd3510feefc7151cf2f102554bbf31bfeb43f23de439f74d2ddf237e70e ]
[ "$(sha256sum "$D/RawJoinedTargets.lean" | cut -c1-64)" = fd43fef57439cd46bb8e293392be22412b762458fc7745308893ef3f7962d74c ]
"$R" -j1 -M1024 --run "$D/RawJoinedTargets.lean" "$A" \
  paper_joint_cell_lambda_specialization0323 submodule_has_graph_chart exists_graph_frame paperLambdaChart_read1442 paperGraphMinor_pivot1442 \
  paper_physical_subset_rank_to_intersection_p60 paper_concrete_raw_subset_rank_p60 paper_raw_subset_poly_actual_p60 paper_original_uniform_subtype0031 > "$D/RawPhysicalLambdaSpecializationAndChartExistence.log"
grep -E '^NAME|^MATCHES' "$D/RawPhysicalLambdaSpecializationAndChartExistence.log"
wc -c "$D/RawPhysicalLambdaSpecializationAndChartExistence.log"
sha256sum "$D/RawPhysicalLambdaSpecializationAndChartExistence.log"
