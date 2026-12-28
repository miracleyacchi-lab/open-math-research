#!/usr/bin/env bash
# Exact actual stock theorem compatibility; no native proof, no original
# exported axiom imported and no native root operation.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ -z "${GITHUB_TOKEN:-}" && -z "${GH_TOKEN:-}" && -z "${H3_RESULT_TOKEN:-}" ]]
test "$(sha256sum "$(readlink -f "$0")"|cut -d' ' -f1)" = "$CAPSULE_SHA"
W=$(mktemp -d "$RUNNER_TEMP/h3-four-squares-stock-compatible.XXXXXXXX");trap 'rm -rf -- "$W"' EXIT
cd "$W";mkdir capsule custody newproof report
mem() { awk -v m="$1" '/^MemAvailable:/{ok=($2>=m)} END{exit !ok}' /proc/meminfo; }
mem 7500000
test "$(df -Pk "$W"|awk 'END{print $4}')" -ge 10000000
cat > transport.json <<'JSON'
{
  "name": "H3-U4-Exact-Original-Four-Squares-Exported-Type-Compatibility-Through-Complete-Proven-Stock-Standard-Only-Source-Capsule-Dec28R2.tar.xz",
  "archive_bytes": 22416,
  "archive_sha256": "c5b1e92e0e3f89db9ba8302dc9ab83a61a59d92bbec911635e9fb156fde7ec58",
  "format": "base64_parts",
  "parts": [
    {
      "commit": "da9e3fbacca8a7548ece010ee325ea754d0fd963",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U4-Exact-Original-Four-Squares-Exported-Type-Compatibility-Through-Complete-Proven-Stock-Standard-Only-Source-Capsule-Dec28R2.tar.xz.b64.txt",
      "blob": "161859767228379a6961e66a42d7464bcd98964b",
      "bytes": 29889,
      "sha256": "c491ddf8c3aa952f1b511e820277ee886e89ea9fa58914f17be1f50357966204"
    }
  ]
}
JSON
python3 - <<'PY'
from pathlib import Path as P
import base64,hashlib,io,json,tarfile,zipfile,urllib.request,urllib.parse,re,time,gzip
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(q):
 assert re.fullmatch(r'[0-9a-f]{40}',q['commit']) and '..' not in P(q['path']).parts
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['commit']+'/'+urllib.parse.quote(q['path'],safe='/')
 for i in range(3):
  try:
   with urllib.request.urlopen(url,timeout=120) as r:b=r.read(q.get('bytes',20000000)+1)
   assert ('bytes' not in q or len(b)==q['bytes']) and sha(b)==q['sha256'],q['path']
   if 'blob' in q:assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob']
   return b
  except Exception:
   if i==2:raise
   time.sleep(2+i)
q=json.loads(P('transport.json').read_text());b=base64.b64decode(get(q['parts'][0]))
assert len(b)==q['archive_bytes'] and sha(b)==q['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 assert all(m.isfile() and len(P(m.name).parts)==1 for m in t.getmembers())
 t.extractall('capsule',filter='data')
c=P('capsule');p=json.loads((c/'manifest.json').read_text());assert p['lean']=='4.33.1' and p['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
# No original split public object goes onto any Lean search path. It is
# only a type metadata source. The exact existing original ZIP final
# part contains this member and all three exact original source files.
b=get(p['original_final_part']);o=p['original_public']
with zipfile.ZipFile(io.BytesIO(b)) as z:
 x=z.read(o['member']);assert len(x)==o['bytes'] and sha(x)==o['sha256']
 P('custody/original-SumFourSquares-public-only.olean').write_bytes(x)
 sp=json.loads((c/'GreedyHalfExactNewThreeStandardModuleSourceClosureAndRequired18FacetReceiptPlan.json').read_text())
 for item in sp['modules']:
  n=item['module'];rel=n.replace('.','/')+'.lean';y=z.read('extra134/'+rel)
  assert len(y)==item['source_bytes'] and sha(y)==item['source_sha256']
  P('custody',n+'.original.lean.txt').write_bytes(y)
 print('ACTUAL_ORIGINAL_USER_PRIMARY_AND_ALL_THREE_ORIGINAL_SOURCE_HASHES_EXACT_ONLY_METADATA_NOT_LEAN_PATH')
# Reconstruct selected old standard pin subset from two existing
# immutable receipts, neither a native proof fetch nor a new old hash.
a=p['old_base'];b=get(a)
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
 x=t.extractfile(a['member']).read();assert sha(x)==a['member_sha256']
a=p['old_delta'];b=b''.join(get(z) for z in a['parts'])
assert len(b)==a['archive_bytes'] and sha(b)==a['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
 y=t.extractfile(a['member']).read();assert sha(y)==a['member_sha256']
need=set((c/'required-stock-four-squares-standard-source-closure-modules.txt').read_text().splitlines())
assert len(need)==3392
f=lambda n:re.sub(r'\.(?:olean\.private|olean\.server|olean|ilean|ir\.sig|ir)$','',n).replace('/','.')
rows=sorted(q for a0 in (x,y) for q in gzip.decompress(a0).decode().splitlines() if f(q.split('\t')[2]) in need)
plain=('\n'.join(rows)+'\n').encode();assert len(rows)==20334 and sha(plain)==p['selected_old_standard_sorted_plain_sha256']
got={f(q.split('\t')[2]) for q in rows};assert len(got)==3389 and need-got==set(p['new_stock_standard_sources'])
P('custody/actual-old-selected-20334.tsv').write_bytes(plain)
print('ACTUAL_OLD_PIN_SUBSET_FROM_TWO_FIXED_PUBLIC_RECEIPTS',len(got),len(rows),sha(plain))
PY
(cd capsule && sha256sum -c SHA256SUMS)
metric() { local phase=$1;shift; printf 'phase=%s\n' "$phase";/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' "$@"; }
metric lean_download timeout 360 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 340 https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o lean.tar.zst
printf '%s  lean.tar.zst\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235|sha256sum -c -
metric lean_unpack timeout 180 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=1
lean --version|tee report/lean.version;grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' report/lean.version
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
metric mathlib_fetch timeout 240 git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 metric mathlib_public_cache_selected_only timeout 900 lake exe cache get Mathlib.NumberTheory.SumFourSquares
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export LEAN_PATH="$LP" LEAN_KERNEL_PATH="$LP" RUNTIME_LIB="$W/lean-4.33.1-linux/lib/lean"
python3 - <<'PY'
from pathlib import Path as P
import hashlib,re,os
sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
roots=[P(x) for x in os.environ['LEAN_PATH'].split(':') if x]+[P(os.environ['RUNTIME_LIB'])]
p=P('custody/actual-old-selected-20334.tsv');assert sha(p)=='08a9bf17d1a309f4bccb7af7fd97a9374657215bcdf3bf671829a85459e274cf'
rows=p.read_text().splitlines();assert len(rows)==20334
for row in rows:
 h,z,rel=row.split('\t');assert not P(rel).is_absolute() and '..' not in P(rel).parts
 base_rel=re.sub(r'\.(?:olean\.private|olean\.server|olean|ilean|ir\.sig|ir)$','.olean',rel)
 b=next((x/base_rel for x in roots if (x/base_rel).is_file()),None)
 assert b is not None,rel
 f=b.with_name(P(rel).name);assert f.is_file() and f.stat().st_size==int(z) and sha(f)==h,rel
print('ACTUAL_STOCK_CACHE_DEPENDENCIES_OLD_20334_FIXED_FACETS_EXACT')
PY
python3 capsule/record-only-selected-sum-four-squares-three-actual-standard-source-and-18-fixed-facets.py capsule/GreedyHalfExactNewThreeStandardModuleSourceClosureAndRequired18FacetReceiptPlan.json "$W/mathlib" "$LP" 5117645d8795f78f40d07fbb857e290129d5b9d1c0dae552124dac3c199899c3 "$W/report/actual-compatible-stock-three-complete-standard-facets.json"
# Three genuinely needed standard modules are new to this physical
# closure. Each actual complete module's proof is independently checked.
for m in Mathlib.Data.ZMod.ValMinAbs Mathlib.FieldTheory.Finite.Basic Mathlib.NumberTheory.SumFourSquares;do
 mem 7500000
 /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "report/$m.K.metrics" timeout 300 leanchecker -v "$m" > "report/$m.K.log" 2>&1
 grep -Fx "replaying $m" "report/$m.K.log"
done
mem 7500000
/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o report/ordinary-stock-named-axioms.metrics timeout 180 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false capsule/AuditActualStockFourSquaresNamedAxiomsDec28.lean > report/ordinary-stock-named-axioms.log 2>&1
python3 - <<'PY'
from pathlib import Path
import re
s=Path('report/ordinary-stock-named-axioms.log').read_text();q=re.findall(r"^'Nat\.sum_four_squares' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(q)==1 and set(q[0].replace(',',' ').split())<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in s
print('ACTUAL_STOCK_NAMED_THEOREM_STANDARD_AXIOMS',q)
PY
stock="$W/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/SumFourSquares.olean"
test -s "$stock" && test -s "$stock.server" && test -s "$stock.private"
actual_stock_sha=$(sha256sum "$stock"|cut -d' ' -f1)
printf 'ORIGINAL_EXPORTED_PRIMARY_SHA %s\nACTUAL_SEPARATE_COMPLETE_STOCK_PRIMARY_SHA %s\n' a0a746ffb875a0452bc5499dbf55349c0fd4d3779b00a637a9a28253bdf5d9a7 "$actual_stock_sha" |tee report/original-versus-actual-stock-primary-bytes.txt
# Compare full type even if the two different serialized primary files
# have different bytes. Never substitute the original exported axiom.
compat=ActualOriginalFourSquaresExportedTypeFromTheProvenCompleteStockStandardDec28
mem 7500000
/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o report/exact-original-type-stock-proof.metrics timeout 300 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run capsule/AuditActualCompleteStockFourSquaresProofExactlyAtOriginalExportedTypeNoNewAxiomDec28R2WIP.lean "$W/custody/original-SumFourSquares-public-only.olean" "$stock" "$compat" "$W/newproof/$compat.olean" > report/exact-original-type-stock-proof.log 2>&1
grep -F 'ORIGINAL_EXPORTED_TYPE_EQUAL_EXACT_STOCK_PRIVATE_AND_ACTUAL_KERNEL_THEOREM_FULL_BODY' report/exact-original-type-stock-proof.log
grep -F 'ACTUAL_COMPATIBLE_STOCK_FOUR_SQUARES_STANDARD_AXIOMS' report/exact-original-type-stock-proof.log
grep -F 'ACTUAL_EXACT_ORIGINAL_PUBLIC_TYPE_PROVED_BY_STOCK_THEOREM_STOCK_KERNEL_DOCHECK_TRUE_NO_ORIGINAL_AXIOM_IMPORTED' report/exact-original-type-stock-proof.log
mem 7500000
LEAN_PATH="$W/newproof:$LP" LEAN_KERNEL_PATH="$W/newproof:$LP" /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o report/independent-compatibility-alias-K.metrics timeout 300 leanchecker -v "$compat" > report/independent-compatibility-alias-K.log 2>&1
grep -Fx "replaying $compat" report/independent-compatibility-alias-K.log
cp capsule/*.lean capsule/manifest.json capsule/*receipt.json capsule/*Plan.json "newproof/$compat.olean" report/
(
 cd report
 find . -maxdepth 1 -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS
 tar -cJf "$W/H3-U4-Actual-Exact-Original-FourSquares-Public-Type-Compatible-Proven-Complete-Stock-Three-Standard-Modules-And-Alias-Independent-K-Dec28.tar.xz" .
)
a="$W/H3-U4-Actual-Exact-Original-FourSquares-Public-Type-Compatible-Proven-Complete-Stock-Three-Standard-Modules-And-Alias-Independent-K-Dec28.tar.xz"
n=$(stat -c %s "$a");h=$(sha256sum "$a"|cut -d' ' -f1)
if [ "$n" -gt 1048576 ];then printf 'H3_ARTIFACT_OVERSIZE %s %s %s\n' "$(basename "$a")" "$n" "$h";exit 88;fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$a")" "$n" "$h"
base64 -w3000 "$a"|sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$h"
printf 'ACTUAL_EXACT_FOUR_SQUARES_STANDARD_COMPATIBILITY_ONLY_NO_NATIVE_ROOT %s\n' "$(sha256sum "$W/newproof/$compat.olean"|cut -d' ' -f1)"
