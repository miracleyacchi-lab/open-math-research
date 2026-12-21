#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?stage}
P=${3:-/tmp/h3-case3a-d9-1015}
shift 3
V4=/tmp/h3-third-wing-a17-fourth-1015-nvXno2
V3=/tmp/h3-third-wing-a17-third-0959-loMS3H
V2=/tmp/h3-third-wing-a17-second-B7e9oL
V1=/tmp/h3-third-wing-a17-first-9Ijcm2
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
W=$B/h3-g9-third-exact
export LEAN_PATH="$V4:$V3:$V2:$V1:$B/h3-residual-1015/obj:$B/h3-residual-0959/obj:/tmp/h3-case3a-two-high-integer-0941-Fm55bL:/tmp/h3-case3a-high-integer-0941-AleKb8:$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
if (($# == 0)); then set -- Case3aD9Plateau1031 OfficialAfterA17FourthAndCase3aD91031; fi
bash "$S/replay-colours.sh" "$B" "$S" "$P" "$@"
