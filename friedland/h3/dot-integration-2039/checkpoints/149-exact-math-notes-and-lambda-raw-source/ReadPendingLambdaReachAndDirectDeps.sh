#!/usr/bin/env bash
set -euo pipefail
# One NEW same pinned provider raw read; only parent-approved safe gap.
W=/workspace/scratch/2ad3bf610b58; D="$W/h3-dot-fb-window"
R="$W/h3-dot-base-recovery/base/v/runtime/bin/lean"
A="$W/h3-dot-base-recovery/base/cache/objects/Actual683.olean"
[ "$(sha256sum "$A" | cut -c1-64)" = 9b63ccd3510feefc7151cf2f102554bbf31bfeb43f23de439f74d2ddf237e70e ]
[ "$(sha256sum "$D/RawExactTypesAndDeps.lean" | cut -c1-64)" = 457e42a725ebfca3ab346f5440273072025431d20d749d3b760cdc709f5d3414 ]
"$R" -j1 -M1024 --run "$D/RawExactTypesAndDeps.lean" "$A" \
 T:RectangularH3.PaperPencil.paper_actual_expanded_lambda_reach0257 \
 T:RectangularH3.PaperPencil.paper_native_expanded_all_lambda_paths0031 \
 T:RectangularH3.PaperPencil.paper_true_lambda_base0256 \
 T:RectangularH3.PaperPencil.paper_plucker_zero_change_frame1442 \
 T:RectangularH3.PaperPencil.paperLambdaChart_eval1442 \
 T:RectangularH3.SharedSpine.submodule_has_full_frame \
 D:RectangularH3.PaperPencil.paper_native_strong50_only_original_row_annihilation \
 D:RectangularH3.PaperPencil.paper_actual_enlarged_weak_count0259 > "$D/RawPaperLambdaReachAndEnlargedWeakDeps.log"
grep -E '^NAME|^ROOT|^MATCHES' "$D/RawPaperLambdaReachAndEnlargedWeakDeps.log"
wc -c "$D/RawPaperLambdaReachAndEnlargedWeakDeps.log"
sha256sum "$D/RawPaperLambdaReachAndEnlargedWeakDeps.log"
