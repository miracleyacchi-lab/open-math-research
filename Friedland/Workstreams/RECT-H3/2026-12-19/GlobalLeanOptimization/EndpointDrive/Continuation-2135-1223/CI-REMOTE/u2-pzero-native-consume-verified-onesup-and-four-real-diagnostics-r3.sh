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
PATCH_NAME='H3-U2-Public-Remote-R3-Patch-To-Audited-Compiler-Base-Consumes-The-Actual-Returned-OneSup-Raw-And-Repairs-All-Four-Observed-Diagnostics-Dec28.tar.xz'
PATCH_COMMIT=65397b568da71f0c7663540c4261fec41bd7f8fb
PATCH_HASH=e2452a2252f3c48261af6f7308b1d89d7088938ca6ce33e0178877ca9c36eb88
PATCH_PATH="${P%/*}/$PATCH_NAME"
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$PATCH_COMMIT/$PATCH_PATH" -o amendment.tar.xz
test "$(wc -c < amendment.tar.xz)" -eq 27200
printf '%s  amendment.tar.xz\n' "$PATCH_HASH" | sha256sum -c -
cd capsule;sha256sum -c SHA256SUMS >/dev/null;cd ..
python3 - <<'PYMERGE'
from pathlib import Path,PurePosixPath
import tarfile,hashlib
base=Path('capsule');patch=Path('amendment.tar.xz')
with tarfile.open(patch,'r:xz') as a:
    seq=a.getmembers();assert len(seq)==24 and len(set(m.name for m in seq))==24
    for m in seq:
        p=PurePosixPath(m.name);assert m.isfile() and not p.is_absolute() and '..' not in p.parts
    sha=lambda b:hashlib.sha256(b).hexdigest()
    rows={line.split('  ',1)[1]:line.split('  ',1)[0]for line in a.extractfile('SHA256SUMS').read().decode().splitlines()}
    assert set(rows)=={m.name for m in seq if m.name!='SHA256SUMS'}
    for n,h in rows.items():
        b=a.extractfile(n).read();assert sha(b)==h,n
        t=base/('SHA256SUMS' if n=='MERGED-SHA256SUMS' else n);t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
name='OneSupOnTheActualFiniteSetOfOwnerBanksIsExactlyTheOriginalIndexedRectangleSpanDec28'
# Only superseded temporary copies from the immutable R2 input are removed, never the raw.
for d,s in [('sources','.lean'),('audit','.audit.lean')]: (base/d/(name+s)).unlink()
pin={n:sha for sha,n in (line.split('  ',1) for line in (base/'SHA256SUMS').read_text().splitlines())}
assert len(pin)==49 and set(pin)=={p.relative_to(base).as_posix()for p in base.rglob('*')if p.is_file()and p!=base/'SHA256SUMS'}
for n,h in pin.items(): assert hashlib.sha256((base/n).read_bytes()).hexdigest()==h,n
PYMERGE
cd capsule;sha256sum -c SHA256SUMS >/dev/null
printf 'H3_U2_REUSED_REAL_RUN %s %s %s\n' 52246886159 161568937790 a9ac4982623364de8b8a708caa49639c699970bf75023e050cb48c7466631902
exec bash ./standalone-paper661-pzero.sh
