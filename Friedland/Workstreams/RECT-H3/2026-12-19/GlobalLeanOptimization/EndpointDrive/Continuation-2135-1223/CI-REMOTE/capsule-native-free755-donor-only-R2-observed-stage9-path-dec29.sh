#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = u2-native-free755-donor-only-e30-r2
self="$(realpath "$0")"; printf '%s  %s\n' "$CAPSULE_SHA" "$self" | sha256sum -c -
G=a9f75778cc905518be9e99df51c4052eebf85085
P=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Native-Free755-Donor-Only-R2-Observed-Stage9-Root-Path-Exact-30-Group-Preflight-Source-Only-Dec29.tar.xz
S=d084657f409963a07c8e7f6770df0d43f22b08dca410bb39b0ba188d070dad9f
W="$(mktemp -d "$RUNNER_TEMP/h3-free755-donor-only.XXXXXXXX")"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$G/$P" -o "$W/source.tar.xz"
printf '%s  %s\n' "$S" "$W/source.tar.xz" | sha256sum -c -
[[ "$(wc -c < "$W/source.tar.xz")" == 37876 ]]
python3 - "$W/source.tar.xz" "$W/src" <<'PY'
import pathlib,tarfile,hashlib,sys
P,D=map(pathlib.Path,sys.argv[1:]);D.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(P,'r:xz')as t:
 n=t.getnames();assert len(n)==10 and len(set(n))==10
 for m in t.getmembers():
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<300000
  (D/m.name).write_bytes(t.extractfile(m).read())
 s={n:h for h,n in (l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
 assert set(s)|{'SHA256SUMS'}==set(n) and all(H((D/n).read_bytes())==h for n,h in s.items())
PY
exec bash "$W/src/launch-only-free755-donor-R2-observed-stage9-path-only-dec29.sh"
