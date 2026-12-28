#!/usr/bin/env bash
# One public read-only computational capsule. This script never writes to GitHub.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
B=8fe2bf1110a625ac442932073009811dfd9de771
H=c5911ffaafb340866c34070869b64c6549ac30b4a69c98e74ea649a97dae2a4c
SIG=840960
P='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Public-Actions-Zero-Private-Actual-Full-Receiver-Rank-And-Every-Original-Sender-Thirteen-Parents-Dec28.tar.xz'
T=$(mktemp -d "$RUNNER_TEMP/h3-actual-U2-zero-private-source.XXXXXXXX")
cd "$T"
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$B/$P" -o capsule.tar.xz
test "$(wc -c < capsule.tar.xz)" -eq "$SIG"
printf '%s  capsule.tar.xz\n' "$H" | sha256sum -c -
mkdir capsule
python3 - <<'PY'
import tarfile
from pathlib import Path, PurePosixPath
with tarfile.open('capsule.tar.xz','r:xz') as t:
    members=t.getmembers()
    assert len(members)==44 and len({m.name for m in members})==44
    for m in members:
        p=PurePosixPath(m.name)
        assert m.isfile() and not p.is_absolute() and '..' not in p.parts
        dest=Path('capsule')/p; dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open('xb') as fp: fp.write(t.extractfile(m).read())
PY
cd capsule
sha256sum -c SHA256SUMS >/dev/null
printf 'H3_U2_IMMUTABLE_INPUT %s %s %s\n' "$B" "$SIG" "$H"
exec bash ./standalone-paper661-pzero.sh
