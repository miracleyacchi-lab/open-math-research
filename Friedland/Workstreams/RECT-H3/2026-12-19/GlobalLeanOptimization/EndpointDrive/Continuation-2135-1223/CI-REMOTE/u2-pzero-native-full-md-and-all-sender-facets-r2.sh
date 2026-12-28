#!/usr/bin/env bash
# One public read-only computational capsule. This script never writes to GitHub.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
B=ad28283d191cb74650b4218d64d996eb61f1ec37
H=da3302b613fe4e7af9b5af7b13249bfa66f5530218dc54597e7a13abae70d22a
SIG=1883820
P='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Public-Actions-One-True-PZero-Effect-With-All-Six-Standard-And-Runtime-Facets-And-Member-Receipts-R2-Dec28.tar.xz'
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
    assert len(members)==45 and len({m.name for m in members})==45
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
