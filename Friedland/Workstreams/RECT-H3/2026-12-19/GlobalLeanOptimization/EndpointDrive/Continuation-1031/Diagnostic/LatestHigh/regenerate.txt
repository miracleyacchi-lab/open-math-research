#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); U=$(realpath "${2:?accepted AxisGraph overlay}")
D=$(cd "$(dirname "$0")" && pwd)
LATEST="${3:?explicit certified latest root, a17fourth or d9}"
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
W=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D/obj:/tmp/h3-third-wing-a17-fourth-1015-nvXno2:$B/h3-case3a-0925.v4sntP/obj:$B/h3-complex-instance-native/obj:$B/h3-residual-0959/obj:/tmp/h3-case3a-odd-0959/obj:/tmp/h3-third-wing-a17-third-0959-loMS3H:/tmp/h3-case3a-two-high-integer-0941-Fm55bL:/tmp/h3-case3a-high-integer-0941-AleKb8:/tmp/h3-case3a-two-0941/obj:/tmp/h3-third-wing-a17-first-9Ijcm2:/tmp/h3-third-wing-a17-second-B7e9oL:$U:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
case "$LATEST" in
 a17fourth)
   m=OfficialHighAfterA17FourthAndD21031
   root=/tmp/h3-third-wing-a17-fourth-1015-nvXno2/OfficialAfterThirdWingA17Fourth1015.olean
   decl=official_high_after_a17_fourth_and_d2_1031 ;;
 d9)
   m=OfficialHighAfterA17FourthAndD91031
   root="${4:?exact accepted D9 root artifact}"
   decl=official_high_after_a17_fourth_and_d9_1031
   export LEAN_PATH="$(dirname "$root"):/tmp/h3-case3a-d9-colour-1031/obj:/tmp/h3-case3a-d9-1015/obj:$LEAN_PATH" ;;
 *) exit 2 ;;
esac
test -s "$root"
cd "$B/h3-restored-v4"
python3 "$W/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$D/$m.lean" --objects "$D/obj" --store "$D/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$D/replay-latest.sh" --timeout 45 --position "Case3a:LatestHigh:$LATEST:1031" \
  --input "$root" --input "$B/h3-case3a-0925.v4sntP/obj/Case3aValidMinimum0925.olean" \
  --decl "RectangularH3.Backwards107.$decl"
