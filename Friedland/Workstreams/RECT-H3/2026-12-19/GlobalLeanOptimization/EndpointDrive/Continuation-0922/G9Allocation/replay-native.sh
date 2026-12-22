#!/usr/bin/env bash
set -euo pipefail
D=$(dirname "$(realpath "$0")"); W=$(realpath "$D/../.."); T="$W/h3-toolchain-0330"
cd "$W"
sha256sum -c --quiet "$D/INPUT-PINS"
P="$D:$W/h3-0922-g9-local:$W/h3-0857-g9-local:$W/h3-publish-0412/OfficialLegacyScopes:$W/h3-publish-0412/G9Physical:$W/h3-publish-0330/G9Physical:$W/h3-publish-0412/G9Recovery:$W/h3-publish-0857/G9Allocation:$W/h3-d2-recovery-0330/foundation-verified:$W/h3-checkpoint-0412-g9-01:$W/h3-publish-0453/G9Physical:$W/h3-publish-0453/G9Budget:$W/h3-publish-0412/G9Budget:$W/h3-publish-0330/G9Budget:$W/h3-publish-0245/G9Budget"
for t in 0203 0134 0113 0027 0005 2342 2320 2258 2232 2123 2018 1920 1854 1828 1759 1732 1703 1624 1353 1552 1522 1445 1331 1422 1312; do
  [[ -d "$W/h3-publish-$t/G9" ]]
  P="$P:$W/h3-publish-$t/G9"
done
for pin in UPSTREAM 1920 2018 2123 2232 2258 2320 2342 0005 0027 0113 0134 0203; do
  sha256sum -c --quiet "h3-publish-0245/G9Budget/$pin-PINS"
done
(cd h3-publish-0245/G9Budget; sha256sum -c --quiet ThirdG9ActualSpecialPlacement0245.accepted ThirdG8ActualSingleStarCost0245.accepted ThirdG8OriginalStarPlacement0245.accepted)
(cd h3-g9-2305-ancestors-0412/Rebuild;
 printf '%s  %s\n' e1e8251ef682cbef5f451a705707cf25ffafcb584102e2e516fb37007d77b339 ThirdG9BridgeCost.olean    473af101b98a875085765d4a0bd1b551fe26a0ae461b5ad903721740a72006f4 ThirdG9LiteralStarBudget.olean    bad275dfc90e7333128f5dc77f0dad951297f6521a28108bfa659a94cf2fc403 ThirdG9SpecialStarPlacement.olean | sha256sum -c --quiet)
P="$P:$W/h3-g9-2305-ancestors-0412/Rebuild:$(cat "$T/LEAN_PATH")"
export LEAN_PATH="$P" LEAN_KERNEL_PATH="$P" H3_LEAN_SHARED_LOCK="$T/h3-lean.lock"
[[ $# -gt 0 && $# -le 2 ]]
for m in "$@"; do
  if [[ ! -s "$D/$m.accepted" ]]; then
    bash "$W/h3-publish-0330/Operations/guarded_verify.sh" "$T/lean-4.33.1-linux/bin" "$m" "$D"
  fi
done
