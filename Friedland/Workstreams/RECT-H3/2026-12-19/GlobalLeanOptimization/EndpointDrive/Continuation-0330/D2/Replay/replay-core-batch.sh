#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); B=$(dirname "$D")
BIN="$B/h3-toolchain-0330/lean-4.33.1-linux/bin"; cd "$D/work"
(( $# >= 1 && $# <= 5 )) || exit 2
: "${H3_PRIOR_REMOTE_SHA:?wait for root read-back of the prior remote seal}"
[[ "$H3_PRIOR_REMOTE_SHA" =~ ^[0-9a-f]{40}$ ]] || exit 2
export PATH="$BIN:$PATH" H3_D2_METRICS="$D/tooling/metrics.py" H3_LEAN_SHARED_LOCK="$B/h3-toolchain-0330/h3-lean.lock"
export LEAN_PATH="$D/work:$D/deps-0113/unpacked/Verified:$D/deps-0005/unpacked/Verified"
export LEAN_KERNEL_PATH="$LEAN_PATH"
for m in "$@"; do
 [[ "$m" =~ ^GF5ShardF42772C([3-9]|[1-6][0-9])$ ]] || exit 2
 [[ ! -e "$m.accepted" && ! -e "$m.olean" ]] || exit 2
 sed -n 's/^theorem \([^ :]*(\?\).*/\1/p' "$m.lean" | sed 's/^/RectangularH3.Packed5.GF5ShardF42772./' > "$m.audit-decls"
 bash "$D/tooling/guarded_verify.sh" "$BIN" "$m" "$D/work"
done
