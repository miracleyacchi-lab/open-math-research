#!/usr/bin/env bash
# Public, standard GitHub runner; read-only downloads, no GitHub cache/artifact writes.
set -euo pipefail
umask 077
D=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_SHA:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-pilot-a.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=ThirdG8RankDP0027
ML=0df444a360eaa60ab8c11dca51a86af692955474
LVER=4.33.1
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'run=%s attempt=%s job=%s execution_sha=%s proof_base=%s\n' "$GITHUB_RUN_ID" "${GITHUB_RUN_ATTEMPT:-}" "${GITHUB_JOB:-}" "$GITHUB_SHA" 8b83ce6ee11fbbb11663cd1a94f751628792b1e1
printf 'mathlib=%s lean=%s threads=1 leanMB=3350 strict_s=22 audit_s=22 independent_s=17\n' "$ML" "$LVER"
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
metric() { local phase=$1; shift; printf 'phase=%s\n' "$phase"; python3 "$D/process_metrics.py" "$@"; }
cd "$W"
metric lean_download timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c -
metric lean_unpack timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee lean.version
grep -F "version $LVER," lean.version
command -v leanchecker
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
metric mathlib_fetch timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
cd mathlib
printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
# Read the pinned public Mathlib release cache, not GitHub Actions cache.
metric mathlib_read_cache timeout 300 lake exe cache get Mathlib.Algebra.Order.Ring.Int
git diff --exit-code -- lake-manifest.json lean-toolchain
(cd .lake/build/lib/lean && sha256sum -c "$D/pilot-A.mathlib.sha256")
cp "$D/$M.lean" "$D/$M.audit-decls" "$W/"
cd "$W"
sha256sum -c "$D/pilot-A.sha256"
{
  printf 'import %s\n' "$M"
  while IFS= read -r name; do
    [[ "$name" =~ ^[A-Za-z_][A-Za-z0-9_.]*$ ]]
    printf '#print axioms %s\n' "$name"
  done < "$M.audit-decls"
} > Audit.lean
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export LEAN_PATH="$W:$LP"
metric dependency_hashes python3 "$D/verify-pins.py" "$D/pilot-A.closure.tsv.gz" "$W/lean-$LVER-linux/lib/lean"
printf 'staging_kib='; du -sk "$W" | cut -f1
df -k "$W"
metric strict timeout 22 lean -j1 -M3350 -DwarningAsError=true -o "$M.olean" "$M.lean" 2>&1 | tee strict.log
metric axiom_audit timeout 22 lean -j1 -M3350 -DwarningAsError=true Audit.lean 2>&1 | tee axioms.log
python3 - "$M.audit-decls" <<'PY'
import re, sys
from pathlib import Path
names=Path(sys.argv[1]).read_text().splitlines()
out=Path('axioms.log').read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(name for name,_ in rows)==sorted(names),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
PY
metric independent timeout 17 leanchecker -v "$M" 2>&1 | tee kernel.log
sha256sum "$M.lean" "$M.olean" strict.log axioms.log kernel.log
python3 - "$D/$M.accepted" "$M.olean" <<'PY'
import hashlib,sys
from pathlib import Path
ref=Path(sys.argv[1]).read_text().splitlines()[1].split()[0]
actual=hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest()
print(f'old_object_sha={ref} exact_old_object={str(ref==actual).lower()}')
# CI passes independently even if compilation emitted different bytes; old/local
# bytes are never replaced automatically and equality is required for reuse.
PY
printf 'CI_A_verification=accepted; publication=none; official_acceptance=none\n'
