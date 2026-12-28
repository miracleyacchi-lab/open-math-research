#!/usr/bin/env bash
set -euo pipefail
umask 077
# Two remaining exact e3 selected quotient-row units. Accepted A+B+C, N and sharp2 never rerun.
# No official-root modification, write to Git, workflow trigger, or cache upload.
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u4-three-plane-sharp-r8-capsule.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-three-plane-sharp.XXXXXXXX")
cd "$work"
mkdir input archives rt e3input
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
data=u4-sharp-exact-capsule-data.tar.xz
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/$data" "$data"
printf '74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1  %s\n' "$data" | sha256sum -c -
tar -xJf "$data" -C input
(cd input; sha256sum -c INPUT-SHA256SUMS)
# Fetch new selected-row source capsule only. Old 13 raw objects and 20,550
# standard facets above are read-only fixed inputs, no old proof recompilation.
new_data=u4-three-plane-sharp-r8-capsule-data.tar.xz
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$new_data" "$new_data"
printf '%s  %s\n' 'b8d7832d7f3c414405fbab150c5b45d507c5a7c687ba85ce6f878d9f4f9aa803' "$new_data" | sha256sum -c -
tar -xJf "$new_data" -C e3input
(cd e3input; sha256sum -c INPUT-SHA256SUMS)

echo 'retrieve only two old exact closure archives from their immutable original Git commits'
python3 - <<'PY'
import json
from pathlib import Path
p=json.loads(Path('input/plan.json').read_text())
for a,(c,h) in p['archive_commit_sha'].items():
    assert '/' not in a and len(c)==40 and len(h)==64
    print(a,c,h)
PY
while read -r archive commit sha; do
    get "$raw/$commit/$root/Resume-1228-U4/$archive" "archives/$archive"
    printf '%s  archives/%s\n' "$sha" "$archive" | sha256sum -c -
done < <(python3 -c 'import json; p=json.load(open("input/plan.json")); [print(a,c,h) for a,(c,h) in p["archive_commit_sha"].items()]')
python3 input/verify.py select
# Remote returned A has already passed ordinary/typed/independent K.
# Retrieve only its immutable raw. Do not compile or reverify old A.
a_archive=H3-CI-U4-E3-1-new-exact-selected-quotient-rows-20261228.tar.xz
get "$raw/b17b297691f38e29582b4fb33e3cd5cc278f0b10/$root/CI-REMOTE/Returns/161577497900-$a_archive.b64.txt" A.b64
base64 -d A.b64 > "$a_archive"
printf '%s  %s\n' a3428246cae4e7d74971dae37894a3bcf83a3fca4c404188886027a8d8b71842 "$a_archive" | sha256sum -c -
python3 - <<'A_ACTUAL'
import hashlib,tarfile,json
from pathlib import Path
archive='H3-CI-U4-E3-1-new-exact-selected-quotient-rows-20261228.tar.xz'
name='U4ActualIndependentSubsetOfTheTrueQuotientRowsGivesOneShortSupportedRealRelationWithoutRankNullityDec28'
sha='5f29148ddc37bbe598244498ad177074ed20f849f5118022648505a464b26601'
with tarfile.open(archive,'r:xz') as t:
    receipt=json.load(t.extractfile('receipt.json'))
    assert receipt['raw_sha256']==sha and receipt['exact_type_checked'] and receipt['independent_kernel']
    b=t.extractfile(name+'.olean').read()
    assert hashlib.sha256(b).hexdigest()==sha
    p=Path('objects')/(name+'.olean'); assert not p.exists(); p.write_bytes(b)
print('OLD_ACCEPTED_A_RAW_ONLY_NO_RECHECK',name,sha)
A_ACTUAL

# Remote returned B has already passed ordinary/typed/independent K.
# Retrieve only its immutable raw. Do not compile or reverify old B.
b_archive=H3-CI-U4-E3-2-new-exact-selected-quotient-rows-20261228.tar.xz
get "$raw/69840c72b35b35b80b7abfd0d49a2ec53b7b51c1/$root/CI-REMOTE/Returns/161582274295-$b_archive.b64.txt" B.b64
base64 -d B.b64 > "$b_archive"
printf '%s  %s\n' 729263c7e8075c3908da89da4813b20f35dd58fd5b4f39022c07e03666a896b2 "$b_archive" | sha256sum -c -
python3 - <<'B_ACTUAL'
import hashlib,tarfile,json
from pathlib import Path
archive='H3-CI-U4-E3-2-new-exact-selected-quotient-rows-20261228.tar.xz'
name='U4EveryActualReceiverIndependentSelectedQuotientRowsAndAllStageLossesPayTheEntireNativeGroupBillDec28'
sha='3c1c39e43cd563ca216f1d480d234fd227f0845c970ddf70aec2d3c0b6bf6a31'
with tarfile.open(archive,'r:xz') as t:
    receipt=json.load(t.extractfile('receipt.json'))
    assert receipt['raw_sha256']==sha and receipt['exact_type_checked'] and receipt['independent_kernel']
    b=t.extractfile(name+'.olean').read()
    assert hashlib.sha256(b).hexdigest()==sha
    p=Path('objects')/(name+'.olean'); assert not p.exists(); p.write_bytes(b)
print('OLD_ACCEPTED_B_RAW_ONLY_NO_RECHECK',name,sha)
B_ACTUAL

# Remote returned C has already passed ordinary/typed/independent K.
# Retrieve only its immutable raw. Do not compile or reverify old C.
c_archive=H3-CI-U4-E3-3-new-exact-selected-quotient-rows-20261228.tar.xz
get "$raw/621a7432edd8d8ebc501131a513058205d727616/$root/CI-REMOTE/Returns/161591391802-$c_archive.b64.txt" C.b64
base64 -d C.b64 > "$c_archive"
printf '%s  %s\n' 9cbe4217be02dec17b27edc325490bc9b6ba355e6fea8cc9d8f7306ee3b88017 "$c_archive" | sha256sum -c -
python3 - <<'C_ACTUAL'
import hashlib,tarfile,json
from pathlib import Path
archive='H3-CI-U4-E3-3-new-exact-selected-quotient-rows-20261228.tar.xz'
name='U4ThreePlaneNativeExactDeltaFromSelectedQuotientRowsAtSharpTwoGPlusOneDec28'
sha='6c4a4dadffa62bf015c587ecee4a2293a260d1ceeb00ba5cb54a6c650c97f4a5'
with tarfile.open(archive,'r:xz') as t:
    receipt=json.load(t.extractfile('receipt.json'))
    assert receipt['raw_sha256']==sha and receipt['exact_type_checked'] and receipt['independent_kernel']
    b=t.extractfile(name+'.olean').read()
    assert hashlib.sha256(b).hexdigest()==sha
    p=Path('objects')/(name+'.olean'); assert not p.exists(); p.write_bytes(b)
print('OLD_ACCEPTED_C_RAW_ONLY_NO_RECHECK',name,sha)
C_ACTUAL

# Exact pinned official Lean 4.33.1 and fixed Mathlib.
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset" | sha256sum -c -
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin"
export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
unset LEAN_PATH LEAN_KERNEL_PATH
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import json; print(*json.load(open("input/plan.json"))["frontier"],sep="\n")')
test "${#front[@]}" = 12
(cd mathlib; lake exe cache get "${front[@]}")
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
python3 input/verify.py pins "$STANDARD_LP"
df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
python3 e3input/verify.py proof
echo 'All emitted U4 objects verified; no official H3 input or cut automatically advanced.'
