#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=independent_true_odd_prefix_and_exact_original_16_mark_label official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Actual-Odd-Prefix-Label-And-Equation16-Two-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz",
  "archive_bytes": 28704,
  "archive_sha256": "12eced00c42c7fb491cc2de8e5470401628a24a78ca09bef70ac0109e54b5565",
  "format": "base64_parts",
  "parts": [
    {
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Prefix-Actual-16-1228/H3-CI-Actual-Odd-Prefix-Label-And-Equation16-Two-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.b64.txt",
      "commit": "d6d2de1dbc32e5e2942ac077da12d1d570b3c273",
      "blob": "f6e6f00a9cde27acf9f16deb55218edb589083b3",
      "bytes": 38273,
      "sha256": "55da095be9353ee1741f5c4d66da78e0c6a3ebab4e84ccdef3cf73748a3dbc73"
    }
  ],
  "actual_locators_R2": [
    {
      "archive_sha256": "eb5a8f84cc28f247e969a7c776211b7b47a15655c3811d48099a14fb4be02a3c",
      "module": "U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2",
      "old": "source/U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2.olean",
      "member": "./source/U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2.olean",
      "raw_sha256": "b84534e51e1a4bf5551b7bc359009b59c65db80e176d59040bbc8df3678918e8",
      "bytes": 575352
    },
    {
      "archive_sha256": "73fe84cc629b9efb083965c12c126d9ede3a9785b0e4780c11a065909e4e8e57",
      "module": "U1SameOriginalPairCoordinatesAreReadAndWrittenByOneOwnerSlotBijectionWithoutExtraChoiceDec28R2",
      "old": "accepted-pure/U1SameOriginalPairCoordinatesAreReadAndWrittenByOneOwnerSlotBijectionWithoutExtraChoiceDec28R2.olean",
      "member": "./accepted-pure/U1SameOriginalPairCoordinatesAreReadAndWrittenByOneOwnerSlotBijectionWithoutExtraChoiceDec28R2.olean",
      "raw_sha256": "3505180ff5773a88aaecc04a3930c2c058dd76d15b7006c4331a8909b6810a96",
      "bytes": 121048
    },
    {
      "archive_sha256": "73fe84cc629b9efb083965c12c126d9ede3a9785b0e4780c11a065909e4e8e57",
      "module": "U1ActualOwnerPartitionAllSameSlotsAndExternalKeyTransportArePureInverseMapsDec28R3",
      "old": "accepted-pure/U1ActualOwnerPartitionAllSameSlotsAndExternalKeyTransportArePureInverseMapsDec28R3.olean",
      "member": "./accepted-pure/U1ActualOwnerPartitionAllSameSlotsAndExternalKeyTransportArePureInverseMapsDec28R3.olean",
      "raw_sha256": "c92c47ad9a79e2fadc90529734e05771e6ba258bd89ef3c38024d16ea9d55513",
      "bytes": 296752
    },
    {
      "archive_sha256": "73fe84cc629b9efb083965c12c126d9ede3a9785b0e4780c11a065909e4e8e57",
      "module": "U1ArbitraryEvenGenuineOwnerOrderPredecessorSuccessorCoreWithoutAnyMathlibOrLargePhysicalParentDec28R5",
      "old": "accepted-pure/U1ArbitraryEvenGenuineOwnerOrderPredecessorSuccessorCoreWithoutAnyMathlibOrLargePhysicalParentDec28R5.olean",
      "member": "./accepted-pure/U1ArbitraryEvenGenuineOwnerOrderPredecessorSuccessorCoreWithoutAnyMathlibOrLargePhysicalParentDec28R5.olean",
      "raw_sha256": "c65e59a2e3ba43bba4569573969d4037822761867d58af0613cbeace6b25876a",
      "bytes": 185328
    },
    {
      "archive_sha256": "73fe84cc629b9efb083965c12c126d9ede3a9785b0e4780c11a065909e4e8e57",
      "module": "U1ActualEvenTwoDirectionAxisExactReadbackAndPredecessorInductionWithoutMathlibDec28",
      "old": "accepted-pure/U1ActualEvenTwoDirectionAxisExactReadbackAndPredecessorInductionWithoutMathlibDec28.olean",
      "member": "./accepted-pure/U1ActualEvenTwoDirectionAxisExactReadbackAndPredecessorInductionWithoutMathlibDec28.olean",
      "raw_sha256": "2600aa061a7a91cdf1bf121a8391fbffb2c678542aca834247e5e7f990274f92",
      "bytes": 292544
    }
  ],
  "source_patches": [
    {
      "module": "U4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28",
      "filename": "U4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28.lean",
      "old_source_sha256": "d6acb42f5302bfe6addfb83e56137fa5ead7597f6a86759fb60039baa3d140e2",
      "prior_R3_sha256": "1580a4a0e8d11e67e5d364ede33df01baf0609dcd0bb40967a35843fa2235952",
      "sha256": "8bee924e41015553b05cf84bb6fbfc94034a583f39a89e08e674371216063918",
      "bytes": 7165,
      "explicit_original_implicit_section_prefix": " {h r B C:ℕ}{E:Type}[Field E][CharZero E]\n (D:Roster h r)(marks:Roster.PairKey B C r→E)\n",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Prefix-Actual-16-1228/R4-ExplicitOriginalSectionBinders/U4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28.lean",
      "commit": "ebe03ca5334c07e3890b58e4c2072614cb161d14",
      "blob": "12733629dd70365d814485651d114ff7cf26dc0e"
    }
  ],
  "prior_accepted_independent_not_an_import": [
    {
      "module": "U4ActualOriginalThreeHeadGroupLabelsAndRealSixteenDec28",
      "archive_name": "H3-CI-Odd-Head-U4ActualOriginalThreeHeadGroupLabelsAndRealSixteenDec28.tar.xz",
      "archive_bytes": 78760,
      "archive_sha256": "bce3ec8fb3a80ccbe41c78b5c5b16dbe1acd79edd1d2b27f9be1e07a1bc7ac3a",
      "raw_sha256": "da2faff3bebb12bb4d9978469a3b45606afe5f5d0871465c489ae2a16e89b1e8",
      "raw_bytes": 291584,
      "source_sha256": "af499ee7f4230bb6a7d5a33c79d4687ac4f62a23b4b905a460092391d24da7be",
      "git_commit": "ff988eaad73b7b8d82bdc7abaaaca4f4a0e8c762",
      "git_path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161596814523-H3-CI-Odd-Head-U4ActualOriginalThreeHeadGroupLabelsAndRealSixteenDec28.tar.xz.b64.txt",
      "encoded_sha256": "47dcc59d4d9070d96a9c8b7b0908d491886099e7e8858dab36a0e0f98cf49ecc",
      "encoded_bytes": 105017,
      "blob": "d3afcf05d3d05c0e66bd0ccc6c65e60d4630ef3f",
      "actual_job": 161596814523
    }
  ],
  "selected_modules": [
    "U4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28"
  ],
  "exact_closed_type_audit_patch": {
    "commit": "ca9df21c07cbebbd27eabcbfc92bfa19e2bed8c8",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Prefix-Actual-16-1228/R5-ExactClosedFullAuditor/AuditU4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28.lean",
    "blob": "8a1751739d135ee251bd85cce00adea65e611a54",
    "bytes": 3141,
    "sha256": "3344bc133c878bc84acbcba130c379bfa14185db6269cb4e7cb9121ba57a2ab6",
    "old_audit_sha256": "4b0d1f2168cf180a0f0408adf1327619e88267c73092bad11c32a5a823501051",
    "filename": "AuditU4TheActualOddHeadThreeArmsKeepEveryOriginalRosterMarkAndConsumeTheExistingRealTwoDimensionalTailInductionDec28.lean"
  }
}
JSON
# Only public immutable Git bytes are requested; no authentication, cache push or repository write.
python3 - <<'PY'
import base64,hashlib,io,json,re,tarfile,urllib.request,urllib.parse,time
from pathlib import Path as P
root=P.cwd();transport=json.loads((root/'transport.json').read_text());C=root/'capsule';C.mkdir();A=root/'accepted';A.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def fetch(q):
 assert re.fullmatch(r'[0-9a-f]{40}',q['commit']) and not q['path'].startswith('/') and '..' not in P(q['path']).parts
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['commit']+'/'+urllib.parse.quote(q['path'],safe='/')
 for attempt in range(3):
  try:
   with urllib.request.urlopen(url,timeout=60) as res:b=res.read(q['bytes']+1)
   assert len(b)==q['bytes'] and sha(b)==q['sha256'],q['path']
   if 'blob' in q:assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
   return b
  except Exception:
   if attempt==2:raise
   time.sleep(2)
def decode(a):
 b=b''.join(fetch(q) for q in a['parts'])
 if a['format']=='base64_parts':b=base64.b64decode(b)
 elif a['format']!='binary':raise ValueError('unknown format')
 assert len(b)==a['archive_bytes'] and sha(b)==a['archive_sha256'],a.get('name')
 return b
z=decode(transport)
with tarfile.open(fileobj=io.BytesIO(z),mode='r:xz') as tr:
 for m in tr.getmembers():
  assert (not m.issym() and not m.islnk() and (m.isdir() or m.isfile()) and not m.name.startswith('/') and '..' not in P(m.name).parts),m.name
  assert P(m.name).parts[0] in ('source','meta','SHA256SUMS'),m.name
 tr.extractall(C,filter='data')
manifest=json.loads((C/'meta/manifest.json').read_text());assert manifest['lean']=='4.33.1' and manifest['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
# Five exact member path repairs verified against the original local archive bytes;
# complete archive SHA and every original object SHA remain unchanged.
assert len(transport['actual_locators_R2'])==5
for z in transport['actual_locators_R2']:
 a=next(a for a in manifest['archives'] if a['archive_sha256']==z['archive_sha256'])
 q=next(q for q in a['members'] if q['module']==z['module'])
 assert q['name']==z['old'] and q['sha256']==z['raw_sha256'] and q['bytes']==z['bytes']
 assert z['member']=='./'+z['old']
 q['name']=z['member']
 print('R2_exact_original_tar_member_locator',q['module'],q['name'],q['sha256'])
for a in manifest['archives']:
 b=decode(a)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for m in a['members']:
   raw=tr.extractfile(m['name']).read();assert len(raw)==m['bytes'] and sha(raw)==m['sha256'],m['module']
   assert re.fullmatch(r'[A-Za-z0-9_]+',m['module'])
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']))
assert len(list(A.glob('*.olean')))==manifest['old_nonstandard_raws']==19
print('all_accepted_original_nonstandard_raws_exact=19')
# Reconstruct exact compiled proof facet TSV from the immutable prior B-R3 source and
# the six explicitly pinned stage2 standard rows. No duplicated standard proof data.
import gzip,csv
spec=manifest['standard_source']
b=decode(spec)
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
 z=tr.extractfile(spec['member']).read()
 assert sha(z)==spec['member_sha256'] and len(z)==spec['member_bytes']
old=list(csv.DictReader(gzip.decompress(z).decode().splitlines(),delimiter='\t'))
need=set((C/'meta/required-standard-modules.txt').read_text().splitlines())
extra=list(csv.DictReader((C/'meta/extra-standard-facets.tsv').read_text().splitlines(),delimiter='\t'))
rows=[q for q in old if q['module'] in need]+extra
assert len(old)==13800 and len(rows)==12810 and len(extra)==6
assert len({(q['module'],q['object_suffix']) for q in rows})==len(rows)
assert {q['module'] for q in rows}==need and len(need)==4270
rows=sorted(rows,key=lambda q:(q['module'],q['object_suffix']))
plain=('module\tobject_suffix\tbytes\tsha256\n'+''.join('\t'.join(q[x] for x in ('module','object_suffix','bytes','sha256'))+'\n' for q in rows)).encode()
assert sha(plain)==manifest['standard_closure_sha256']
(C/'meta/standard-closure.tsv').open('xb').write(plain)
print('exact_standard_rows_reconstructed_from_B_R3_and_six_fixed_stage2_pins',len(rows),sha(plain))
patchdir=root/'patch-source-R5';patchdir.mkdir()
assert len(transport['source_patches'])==1
for z in transport['source_patches']:
 old=(C/'source'/z['filename']).read_bytes()
 assert sha(old)==z['old_source_sha256'];new=fetch(z)
 hs=lambda b:re.findall(r'(?ms)^theorem\b.*?:=\s*by(?=\n)',b.decode())
 oldh,newh=hs(old),hs(new)
 assert len(oldh)==len(newh)==4 and newh[0].replace(z['explicit_original_implicit_section_prefix'],'',1)==oldh[0] and newh[1:]==oldh[1:]
 (patchdir/z['filename']).open('xb').write(new)
 print('R5_preserved_original_theorem_headers_with_explicit_original_section_binders',z['module'],len(hs(old)),z['sha256'])
z=transport['exact_closed_type_audit_patch'];old=(C/'source'/z['filename']).read_bytes()
assert sha(old)==z['old_audit_sha256'];new=fetch(z)
want=old.decode().replace('variable {h r B C:ℕ}{E:Type}[Field E][CharZero E]\nvariable (D:Roster h r)(marks:Roster.PairKey B C r→E)\n','')
want=want.replace(' : ∀ (dir:D.Within 0→P3 E)',' : ∀ {h r B C:ℕ}{E:Type}[Field E][CharZero E] (D:Roster h r)(marks:Roster.PairKey B C r→E),\n ∀ (dir:D.Within 0→P3 E)')
assert want.encode()==new and want.count('∀ {h r B C:ℕ}{E:Type}[Field E][CharZero E]')==4
(patchdir/z['filename']).open('xb').write(new)
print('actual_exact_closed_full_quantifier_type_audit_four_no_source_math_change',z['sha256'])
PY
(cd capsule && sha256sum -c SHA256SUMS)
metric() { local phase=$1;shift; printf 'phase=%s\n' "$phase"; /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' "$@"; }
metric lean_download timeout 300 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 280 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG"|sha256sum -c -
metric lean_unpack timeout 180 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH" LEAN_NUM_THREADS=1
lean --version | tee lean.version; grep -F "version $LVER," lean.version; command -v leanchecker
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
metric mathlib_fetch timeout 200 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
mapfile -t CACHE_MODULES < <(python3 -c 'import json; print("\n".join(json.load(open("capsule/meta/manifest.json"))["mathlib_frontier"]))')
(cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 metric mathlib_public_read_cache timeout 900 lake exe cache get "${CACHE_MODULES[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export LEAN_PATH="$LP" RUNTIME_LIB="$W/lean-$LVER-linux/lib/lean"
# Fixed source-closure SHA and every actual standard .olean/private/server are verified.
python3 - <<'PY'
import csv,gzip,hashlib,json,os,re
from pathlib import Path as P
root=P.cwd();c=root/'capsule/meta/standard-closure.tsv';meta=json.loads((root/'capsule/meta/manifest.json').read_text())
assert hashlib.file_digest(c.open('rb'),'sha256').hexdigest()==meta['standard_closure_sha256']
paths=[P(x) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]+[P(os.environ['RUNTIME_LIB'])]
with c.open('r',newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
assert len(rows)==meta['standard_variants']==12810
for q in rows:
 m,ext=q['module'],q['object_suffix'];assert re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m);assert ext in ('.olean','.olean.private','.olean.server')
 rel=P(m.replace('.','/'));b=next((p/(str(rel)+'.olean') for p in paths if (p/(str(rel)+'.olean')).is_file()),None)
 assert b is not None,m
 f=b.with_name(rel.name+ext);assert f.is_file() and f.stat().st_size==int(q['bytes']),str(f)
 assert hashlib.file_digest(f.open('rb'),'sha256').hexdigest()==q['sha256'],str(f)
print('pinned_standard_variants_verified',len(rows))
PY
mkdir newproof
export LEAN_PATH="$W/newproof:$W/accepted:$LP" LEAN_KERNEL_PATH="$W/newproof:$W/accepted:$LP"
cp capsule/source/*.lean newproof/
cp patch-source-R5/*.lean newproof/
df -k "$W";grep -E '^Mem(Total|Available):' /proc/meminfo
mapfile -t MODULES < <(python3 -c 'import json; print("\n".join(json.load(open("transport.json"))["selected_modules"]))')
cd newproof
declare -A VERIFIED_NEW=()
accepted_count=0
for m in "${MODULES[@]}"; do
 [[ "$m" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]
 test ! -e "$m.olean"
 missing=0
 while IFS= read -r parent; do
   if [ "${VERIFIED_NEW[$parent]:-0}" != 1 ]; then printf 'H3_CI_NEW_LOCAL_SKIP %s exact_new_parent_not_accepted=%s\n' "$m" "$parent";missing=1;fi
 done < <(python3 - "$m" <<'PYDEPS'
import sys,re,json
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());names={x['module'] for x in meta['new_modules']}
for n in re.findall(r'^import (\S+)',P(m+'.lean').read_text(),re.M):
 if n in names:print(n)
PYDEPS
)
 if [ "$missing" = 1 ]; then continue; fi
 printf 'new_module=%s\n' "$m"
 awk '/^MemAvailable:/{seen=1; if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.strict.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" 2>&1 | tee "$m.strict.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=strict exit=%s\n' "$m" "$rc"; sha256sum "$m.strict.log"; continue; fi
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.type.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$m.lean" 2>&1 | tee "$m.type.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=type exit=%s\n' "$m" "$rc"; sha256sum "$m.type.log"; continue; fi
 python3 - "$m" <<'PY'
import json,re,hashlib,sys
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());q=next(x for x in meta['new_modules'] if x['module']==m)
sha=lambda f:hashlib.file_digest(P(f).open('rb'),'sha256').hexdigest()
t=json.loads(P('../transport.json').read_text());patch=next(x for x in t['source_patches'] if x['module']==m)
assert patch['old_source_sha256']==q['source_sha256'] and sha(m+'.lean')==patch['sha256'] and t['exact_closed_type_audit_patch']['old_audit_sha256']==q['audit_sha256'] and sha('Audit'+m+'.lean')==t['exact_closed_type_audit_patch']['sha256']
out=P(m+'.type.log').read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(x for x,_ in rows)==sorted(q['audit_theorems']),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
assert 'sorryAx' not in out
# Verify actual original theorem declarations in addition to the exact typed aliases.
P('OriginalAxioms'+m+'.lean').write_text('import '+m+'\n'+'\n'.join('#print axioms '+x for x in q['original_theorems'])+'\n')
PY
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.original-axioms.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "OriginalAxioms$m.lean" 2>&1 | tee "$m.original-axioms.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=original-axioms exit=%s\n' "$m" "$rc"; sha256sum "$m.original-axioms.log"; continue; fi
 if /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.K.metrics" timeout 180 leanchecker -v "$m" 2>&1 | tee "$m.K.log"; then :; else rc=$?; printf 'H3_CI_NEW_LOCAL_FAIL %s phase=K exit=%s\n' "$m" "$rc"; sha256sum "$m.K.log"; continue; fi
 python3 - "$m" <<'PY'
import json,re,hashlib,sys,os
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());q=next(x for x in meta['new_modules'] if x['module']==m)
out=P(m+'.original-axioms.log').read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(x for x,_ in rows)==sorted(q['original_theorems']),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,a in rows),rows
assert 'sorryAx' not in out
assert 'replaying '+m in P(m+'.K.log').read_text()
sha=lambda f:hashlib.file_digest(P(f).open('rb'),'sha256').hexdigest()
files=[m+'.olean',m+'.lean','Audit'+m+'.lean','OriginalAxioms'+m+'.lean']+[m+'.'+x for x in ['strict.log','strict.metrics','type.log','type.metrics','original-axioms.log','original-axioms.metrics','K.log','K.metrics']]
rep=dict(scope='new_local_physical_head_source_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=sha(m+'.lean'),original_selected_source_sha256=q['source_sha256'],exact_full_quantified_type_audit_only_corrected=True,original_unmodified_type_audit_sha=q['audit_sha256'],closed_audit_sha=sha('Audit'+m+'.lean'),prior_independent_accepted_not_recompiled=json.loads(P('../transport.json').read_text())['prior_accepted_independent_not_an_import'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.verified').is_file()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],standard_closure_format=meta['standard_closure_format'],actual_locator_repairs=json.loads(P('../transport.json').read_text())['actual_locators_R2'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PY
 unit="$W/out-$m";mkdir "$unit"
 cp "$m.olean" "$m.lean" "Audit$m.lean" "OriginalAxioms$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$unit/"
 (cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
 filename="H3-CI-Odd-Head-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
 bytes=$(stat -c %s "$W/$filename");sha=$(sha256sum "$W/$filename"|cut -d' ' -f1)
 if [ "$bytes" -gt 1048576 ]; then printf 'H3_ARTIFACT_OVERSIZE %s %s %s\n' "$filename" "$bytes" "$sha"
 else printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$filename" "$bytes" "$sha"
      base64 -w3000 "$W/$filename"|sed 's/^/H3_ARTIFACT_CHUNK /'
      printf 'H3_ARTIFACT_END %s\n' "$sha"
 fi
 touch "$m.verified"
 VERIFIED_NEW[$m]=1
 accepted_count=$((accepted_count+1))
 printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s official_root_unchanged\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
done
printf 'H3_CI_ODD_PREFIX_R5_ONLY_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 1
