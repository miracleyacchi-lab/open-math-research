#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247
bash "$S/replay-staged-fixedp-2348.sh" "$B" \
 SharedSpineActualContactKernelGap SharedSpineActualContactCoefficient \
 SharedSpinePolynomialRankExtend SharedSpineRawNormalRankExtend SharedSpineContactActualTwoMaxima \
 SharedSpineActualProjectedPureRaw SharedSpineActualProjectedPureContact SharedSpineActualPureRadical \
 SharedSpineActualRawNormalTensor SharedSpineActualNativeJ SharedSpineActualNativeAllPure \
 SharedSpineActualTwoMaximaExist SharedSpineActualNativeAnnihilator \
 SharedSpineRawPairNormalQuotient SharedSpineActualContactRawReadback SharedSpineActualOutsideSpan
