#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = u2-v24-79-principal-open-two-original-r2
printf '%s  %s\n' "$CAPSULE_SHA" "$(realpath "$0")" | sha256sum -c -
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
W="$(mktemp -d "$RUNNER_TEMP/h3-principal-open-source.XXXXXXXX")"
ROOT='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ ]]
test "$CAPSULE_PATH" = "${PREFIX}capsule-v24-79-principal-open-two-original-r2-dec29.sh"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "$ROOT/$CAPSULE_COMMIT/${PREFIX}H3-U2-V24-79-Two-Original-Principal-Open-Integral-Specialization-And-Square-Rational-Chart-Fixed-Seven-New-Stock-Source-Only-Dec29.tar.xz" -o "$W/source.tar.xz"
printf '%s  %s\n' 'ad8f415d3bb6b5de3674b96c667fc522a6e29569074efa88588b725a83e64f63' "$W/source.tar.xz" | sha256sum -c -
test "$(wc -c < "$W/source.tar.xz")" = 123304
python3 - "$W" <<'PYARC'
import pathlib,tarfile,hashlib,sys
W=pathlib.Path(sys.argv[1]);D=W/'source';D.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(W/'source.tar.xz','r:xz')as t:
 n=t.getnames();assert len(n)==len(set(n))==13
 for m in t.getmembers():
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<5000000
  (D/m.name).write_bytes(t.extractfile(m).read())
 s={n:h for h,n in(l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
 assert set(n)==set(s)|{'SHA256SUMS'} and all(H((D/k).read_bytes())==h for k,h in s.items())
PYARC
export H3_REVIEWED_DRAFT_DIR="$W/source"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/principal-open-new-actual"
bash "$H3_REVIEWED_DRAFT_DIR/run-principal-open-two-exact-new-stages-dec29.sh"
