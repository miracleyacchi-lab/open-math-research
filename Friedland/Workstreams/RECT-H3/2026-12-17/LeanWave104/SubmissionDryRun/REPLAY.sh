#!/usr/bin/env bash
# Exact unmodified LTS check.sh. This does not submit or write to upstream.
set -eu
p="$(cd "$(dirname "$0")" && pwd)"
base=/workspace/scratch/2ad3bf610b58/h3-recovery101
cd "$p/runner"
sha256sum --strict -c "$p/UPSTREAM_SHA256"
sha256sum --strict -c "$p/CANDIDATE_SHA256"
[[ "$(git -C "$p/upstream" rev-parse HEAD)" = 4a07ee3bf40782e575ca122ebe96af874212ac76 ]]
[[ "$(git -C "$p/fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
[[ "$(git -C "$base/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474 ]]
[[ -f "$base/mathlib/.lake/build/lib/lean/Mathlib.olean" ]]
exec 9>/tmp/h3-wave101-lean.lock
flock -w 1200 9 || exit 84
m=$(awk '$1=="MemAvailable:"{print $2}' /proc/meminfo)
((m>=7400000)) || { echo "memory gate $m"; exit 85; }
export PATH="$base/lean/bin:$PATH" LEAN_NUM_THREADS=1 OMA_FC="$p/fc" OMA_LINT_MERGED=1
name=Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean
cpu=$(awk '/Cpus_allowed_list:/{print $2}' /proc/self/status | cut -d, -f1 | cut -d- -f1)
set +e
timeout -k5 1200 taskset -c "$cpu" bash tools/check.sh "$PWD/reductions/$name" "$p/verdict-current.json" > "$p/check-current.log" 2>&1
rc=$?; echo "$rc" > "$p/check-current.exit"; exit "$rc"
