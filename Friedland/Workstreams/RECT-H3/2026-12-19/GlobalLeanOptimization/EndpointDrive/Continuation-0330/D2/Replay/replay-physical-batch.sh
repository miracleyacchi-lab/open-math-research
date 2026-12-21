#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); B=$(dirname "$D")
BIN="$B/h3-toolchain-0330/lean-4.33.1-linux/bin"; cd "$D/work"
(( $# >= 1 && $# <= 5 )) || exit 2
: "${H3_PRIOR_REMOTE_SHA:?wait for root read-back of the prior remote seal}"
: "${H3_D2_STRICT_EXTRA:?must contain the certified D2 foundation + Mathlib exact paths}"
: "${H3_D2_KERNEL_EXTRA:?must contain the independent foundation + Mathlib exact paths}"
[[ "$H3_PRIOR_REMOTE_SHA" =~ ^[0-9a-f]{40}$ ]] || exit 2
export PATH="$BIN:$PATH" H3_LEAN_SHARED_LOCK="$B/h3-toolchain-0330/h3-lean.lock"
export LEAN_PATH="$D/work:$D/deps-0134/unpacked/General/Verified:$D/deps-0113/unpacked/Verified:$D/deps-0005/unpacked/Verified:$H3_D2_STRICT_EXTRA"
export LEAN_KERNEL_PATH="$D/work:$D/deps-0134/unpacked/General/Verified:$D/deps-0113/unpacked/Verified:$D/deps-0005/unpacked/Verified:$H3_D2_KERNEL_EXTRA"
for m; do
 [[ "$m" =~ ^GF5ShardF42772[A-Za-z0-9_]+$ ]] || exit 2
 [[ ! -e "$m.accepted" && ! -e "$m.olean" ]] || exit 2
 sed -n 's/^theorem \([^ :]*(\?\).*/\1/p' "$m.lean" | sed 's/^/RectangularH3.Packed5.GF5ShardF42772./' > "$m.audit-decls"
 bash "$B/h3-publish-0330/Operations/guarded_verify.sh" "$BIN" "$m" "$D/work"
done
