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
PATCH_NAME='H3-U2-Thin-Public-R4-Three-Endpoints-Only-With-Actual-R3-Return-By-Immutable-Remote-Reference-Dec28.tar.xz'
PATCH_COMMIT=d07e71bba51d4641d4e296dea562f59540690de0
PATCH_HASH=08860b0918cb853bfad2edd1c40e8e79d0c67300c68e2443a0b0f6ed356c0266
PATCH_PATH="${P%/*}/$PATCH_NAME"
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$PATCH_COMMIT/$PATCH_PATH" -o amendment.tar.xz
test "$(wc -c < amendment.tar.xz)" -eq 24552
printf '%s  amendment.tar.xz\n' "$PATCH_HASH" | sha256sum -c -
cd capsule;sha256sum -c SHA256SUMS >/dev/null;cd ..
ORIG_RETURN=9633e7656908a32dc7703e1b763906a787184ff8
ORIG_ENCODED="${P%/*}/Returns/161573084085-H3-U2-Actions-Return.tar.xz.b64.txt"
timeout 120 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$ORIG_RETURN/$ORIG_ENCODED" -o eight.actual.b64
test "$(wc -c < eight.actual.b64)" -le 410000
base64 -d eight.actual.b64 > eight.actual.tar.xz
test "$(wc -c < eight.actual.tar.xz)" -eq 295992
printf '%s  eight.actual.tar.xz\n' 1e87abdfbb1f23b2746fcac9112d4f58d3aaf678d707e2195fc7f9f88dabef53 | sha256sum -c -
python3 - <<'PYMERGE'
from pathlib import Path,PurePosixPath
import tarfile,hashlib
base=Path('capsule');patch=Path('amendment.tar.xz')
with tarfile.open(patch,'r:xz') as a:
    seq=a.getmembers();assert len(seq)==12 and len(set(m.name for m in seq))==12
    for m in seq:
        p=PurePosixPath(m.name);assert m.isfile() and not p.is_absolute() and '..' not in p.parts
    sha=lambda b:hashlib.sha256(b).hexdigest()
    rows={line.split('  ',1)[1]:line.split('  ',1)[0]for line in a.extractfile('SHA256SUMS').read().decode().splitlines()}
    assert set(rows)=={m.name for m in seq if m.name!='SHA256SUMS'}
    for n,h in rows.items():
        b=a.extractfile(n).read();assert sha(b)==h,n
        t=base/('SHA256SUMS' if n=='MERGED-SHA256SUMS' else n);t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
import json
plan=json.loads((base/'plan.json').read_text())
actual=plan['reused_all_eight_new_true_R3_modules']
with tarfile.open('eight.actual.tar.xz','r:xz') as ret:
    seq=ret.getmembers();assert len(seq)==50 and len(set(m.name for m in seq))==len(seq)
    for m in seq:
        p=PurePosixPath(m.name);assert m.isfile() and not p.is_absolute() and '..' not in p.parts
    sums=ret.extractfile('SHA256SUMS').read();assert sha(sums)==actual['member_sha_sums']
    rows={line.split('  ',1)[1]:line.split('  ',1)[0]for line in sums.decode().splitlines()}
    assert set(rows)=={m.name for m in seq if m.name!='SHA256SUMS'}
    for n,h in rows.items():assert sha(ret.extractfile(n).read())==h,n
    raw=actual['accepted'];assert len(raw)==8
    for n,h in raw.items():
        b=ret.extractfile('accepted/'+n+'.olean').read();assert sha(b)==h
        dest=base/'raw'/(n+'.olean');assert not dest.exists();dest.write_bytes(b)
    dest=base/'r3-receipt';dest.mkdir(exist_ok=True)
    (dest/'receipt.json').write_bytes(ret.extractfile('receipt.json').read());(dest/'SHA256SUMS').write_bytes(sums)
for name in json.loads((base/'removed-already-accepted-from-strict-list.json').read_text()):
    path=PurePosixPath(name);assert len(path.parts)==2 and path.parts[0]in ('sources','audit') and name.endswith('.lean')
    (base/path).unlink()
pin={n:sha for sha,n in (line.split('  ',1) for line in (base/'SHA256SUMS').read_text().splitlines())}
assert len(pin)==39 and set(pin)=={p.relative_to(base).as_posix()for p in base.rglob('*')if p.is_file()and p!=base/'SHA256SUMS'}
for n,h in pin.items(): assert hashlib.sha256((base/n).read_bytes()).hexdigest()==h,n
PYMERGE
cd capsule;sha256sum -c SHA256SUMS >/dev/null
printf 'H3_U2_REUSED_REAL_RETURN %s %s %s\n' 52248183296 161573084085 1e87abdfbb1f23b2746fcac9112d4f58d3aaf678d707e2195fc7f9f88dabef53
exec bash ./standalone-paper661-pzero.sh
