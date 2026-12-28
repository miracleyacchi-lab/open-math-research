#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=exact_ten_definition_only_original_low_bank89_and_four_actual_native_scalar_consumer_theorems official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Fourth-Original-Low-Bank89-Ten-Exact-Definition-Selector-And-Four-Native-Band-Shape-Theorems-UNVERIFIED-Dec28.tar.xz",
  "archive_bytes": 61380,
  "archive_sha256": "78ac3477b1177736cc17633f839325d8b5020036f9a20083761b7fe14b5f0253",
  "format": "base64_parts",
  "parts": [
    {
      "commit": "2c1dea043713603c78afa20a2a45b9849a698e12",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Final-Actual-Head-And-Tail-1228/H3-CI-Fourth-Original-Low-Bank89-Ten-Exact-Definition-Selector-And-Four-Native-Band-Shape-Theorems-UNVERIFIED-Dec28.tar.xz.b64.txt",
      "bytes": 81841,
      "sha256": "bb9b98438eafc42bb91d814ebe01ba61f459d9e42be69b38a0a218a81fc17fb2",
      "blob": "5ff9cc85c10b0ff49252f3783ee8c0e4d89a746d"
    }
  ]
}
JSON
# Only public immutable Git bytes are requested; no authentication, cache push or repository write.
python3 - <<'PY'
import base64,hashlib,io,json,lzma,re,tarfile,urllib.request,urllib.parse,time
from pathlib import Path as P
root=P.cwd();transport=json.loads((root/'transport.json').read_text());C=root/'capsule';C.mkdir();A=root/'accepted';A.mkdir();D=root/'donor-only';D.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def fetch(q):
 assert re.fullmatch(r'[0-9a-f]{40}',q['commit']) and not q['path'].startswith('/') and '..' not in P(q['path']).parts
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['commit']+'/'+urllib.parse.quote(q['path'],safe='/')
 for attempt in range(3):
  try:
   with urllib.request.urlopen(url,timeout=60) as res:b=res.read(q.get('bytes',q.get('max_bytes',0))+1)
   if 'sha256' in q:assert len(b)==q['bytes'] and sha(b)==q['sha256'],q['path']
   else:assert len(b)<=q['max_bytes'],q['path']
   if 'blob' in q:assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
   return b
  except Exception:
   if attempt==2:raise
   time.sleep(2)
def decode(a):
 if a['format']=='base64_parts_individual':
  chunks=[]
  for q in a['parts']:
   raw=base64.b64decode(fetch(q));assert len(raw)==q['raw_bytes'] and sha(raw)==q['raw_sha256'];chunks.append(raw)
  b=b''.join(chunks)
 else:
  b=b''.join(fetch(q) for q in a['parts'])
  if a['format']=='base64_parts':b=base64.b64decode(b)
  elif a['format'] not in ('binary','binary_xz_raw'):raise ValueError('unknown format')
 assert len(b)==a['archive_bytes'] and sha(b)==a['archive_sha256'],a.get('name')
 return b
z=decode(transport)
with tarfile.open(fileobj=io.BytesIO(z),mode='r:xz') as tr:
 for m in tr.getmembers():
  assert (not m.issym() and not m.islnk() and (m.isdir() or m.isfile()) and not m.name.startswith('/') and '..' not in P(m.name).parts),m.name
  assert P(m.name).parts[0] in ('source','meta','donors','SHA256SUMS'),m.name
 tr.extractall(C,filter='data')
manifest=json.loads((C/'meta/manifest.json').read_text());assert manifest['lean']=='4.33.1' and manifest['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
for a in manifest['archives']:
 b=decode(a)
 for m in a['members']:
  if a['format']=='binary_xz_raw':raw=lzma.decompress(b)
  else:
   with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:raw=tr.extractfile(m['name']).read()
  assert len(raw)==m['bytes'] and sha(raw)==m['sha256'],m['module']
  assert re.fullmatch(r'[A-Za-z0-9_]+',m['module'])
  ((A if m['role']=='accepted' else D)/(m['module']+'.olean')).open('xb').write(raw)
 print('actual_exact_original_archive',a['name'],a['archive_sha256'],len(a['members']))
q=manifest['embedded_scope_donor'];raw=(C/'donors'/(q['module']+'.olean')).read_bytes()
assert len(raw)==q['bytes'] and sha(raw)==q['sha256']
(D/(q['module']+'.olean')).open('xb').write(raw)
assert len(list(A.glob('*.olean')))==manifest['old_nonstandard_raws']==6
assert len(list(D.glob('*.olean')))==manifest['external_donor_count']+1==4
print('actual_original_nonstandard_import_parents=6; separate_data_only_donors=4')
# Reconstruct exact compiled proof facet TSV from the immutable prior B-R3 source and
# zero additional standard rows. No duplicated standard proof data.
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
assert len(old)==13800 and len(rows)==manifest['standard_variants'] and len(extra)==manifest['standard_new_rows_hashed']
assert len({(q['module'],q['object_suffix']) for q in rows})==len(rows)
assert {q['module'] for q in rows}==need and len(need)==manifest['standard_modules']
rows=sorted(rows,key=lambda q:(q['module'],q['object_suffix']))
plain=('module\tobject_suffix\tbytes\tsha256\n'+''.join('\t'.join(q[x] for x in ('module','object_suffix','bytes','sha256'))+'\n' for q in rows)).encode()
assert sha(plain)==manifest['standard_closure_sha256']
(C/'meta/standard-closure.tsv').open('xb').write(plain)
print('exact_standard_rows_reconstructed_from_B_R3_with_zero_original_extra_rows',len(rows),sha(plain))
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
assert len(rows)==meta['standard_variants']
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
df -k "$W";grep -E '^Mem(Total|Available):' /proc/meminfo
mapfile -t MODULES < <(python3 -c 'import json; print("\n".join(x["module"] for x in json.load(open("capsule/meta/manifest.json"))["new_modules"]))')
cd newproof
# The four original raw donors are intentionally NOT in LEAN_PATH.
m=U4MiniExactOriginalBank89AcceptAndExistingNegativeGuardDefinitionValuesDec28
g=ReplayOnlyTenRemainingOriginalBank89AcceptAndGuardDefinitionValuesDec28
awk '/^MemAvailable:/{seen=1; if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
metric generator_strict timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$g.lean" 2>&1 | tee "$m.generator-strict.log"
/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.generator.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$g.lean" "$W/donor-only/Target.olean" "$W/donor-only/U3U5TheSelectivelyReplayedOriginalV24BankPayloadAndUpperFiveOwnerGateDec27.olean" "$W/donor-only/ThirdOfficialAfterRestored387Ends.olean" "$W/donor-only/U3AnyTrueOriginalFiveOrOtherOwnerNativeBankPaysTheEntireThirdAtThoseFormatsForEveryScopeDec27.olean" "$m" "$m.olean" 2>&1 | tee "$m.generator.log"
test "$(grep -c '^actual exact type/value/safety ' "$m.generator.log")" = 10
grep -Fx 'TEN_ADDITIONAL_ACTUAL_ORIGINAL_BANK89_ACCEPT_AND_GUARD_DEFINITIONS_STOCK_REPLAY_DO_CHECK_TRUE' "$m.generator.log"
/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.audit.metrics" timeout 150 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$m.lean" 2>&1 | tee "$m.audit.log"
/usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' -o "$m.K.metrics" timeout 150 leanchecker -v "$m" 2>&1 | tee "$m.K.log"
python3 - "$m" <<'PYSEL'
import os,json,hashlib,re,sys
from pathlib import Path as P
m=sys.argv[1];meta=json.loads(P('../capsule/meta/manifest.json').read_text());q=meta['selector']
out=P(m+'.audit.log').read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(n for n,a in rows)==sorted(q['names']),rows
assert not any(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'} for _,a in rows) and 'sorryAx' not in out
assert 'replaying '+m in P(m+'.K.log').read_text()
sha=lambda p:hashlib.file_digest(P(p).open('rb'),'sha256').hexdigest()
assert sha(q['source'])==q['source_sha256']
files=[m+'.olean',q['source'],q['audit']]+[m+'.'+n for n in ('generator-strict.log','generator.log','generator.metrics','audit.log','audit.metrics','K.log','K.metrics')]
rep={'module':m,'kind':'generator ordinary strict, selected original definition replay doCheck=true with exact original type/value/levels/safety, standard axioms only and independent K; not normal frontend theorem generation','object_sha256':sha(m+'.olean'),'original_donor_and_accepted_parents':meta['archives'],'embedded_scope_donor':meta['embedded_scope_donor'],'exact_name_axioms':rows,'standard_closure_sha256':meta['standard_closure_sha256'],'runner':os.environ.get('GITHUB_RUN_ID',''),'capsule':os.environ['CAPSULE_ID'],'script_sha256':os.environ['CAPSULE_SHA'],'files':{p:{'bytes':P(p).stat().st_size,'sha256':sha(p)} for p in files},'official_acceptance':False}
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PYSEL
unit="$W/out-$m";mkdir "$unit"
cp "$m.olean" "$g.lean" "Audit$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$W/capsule/meta/manifest.json" "$unit/"
(cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
filename="H3-CI-Odd-Head-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
bytes=$(stat -c %s "$W/$filename");sha=$(sha256sum "$W/$filename"|cut -d' ' -f1)
if [ "$bytes" -gt 1048576 ]; then printf 'H3_ARTIFACT_OVERSIZE %s %s %s\n' "$filename" "$bytes" "$sha"; exit 1; fi
printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$filename" "$bytes" "$sha"
base64 -w3000 "$W/$filename"|sed 's/^/H3_ARTIFACT_CHUNK /'
printf 'H3_ARTIFACT_END %s\n' "$sha"
printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s generated_selected_defs_only_no_official_root\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
touch "$m.verified"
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
assert sha(m+'.lean')==q['source_sha256'] and sha('Audit'+m+'.lean')==q['audit_sha256']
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
rep=dict(scope='original_native_bank89_exact_low_shape_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=q['source_sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={meta['selector']['module']:sha(meta['selector']['module']+'.olean')},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],standard_closure_format=meta['standard_closure_format'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PY
 unit="$W/out-$m";mkdir "$unit"
 cp "$m.olean" "$m.lean" "Audit$m.lean" "OriginalAxioms$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$unit/"
 (cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
 filename="H3-CI-Odd-Head-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
 bytes=$(stat -c %s "$W/$filename");sha=$(sha256sum "$W/$filename"|cut -d' ' -f1)
 if [ "$bytes" -gt 1048576 ]; then printf 'H3_ARTIFACT_OVERSIZE %s %s %s\n' "$filename" "$bytes" "$sha"; continue
 else printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$filename" "$bytes" "$sha"
      base64 -w3000 "$W/$filename"|sed 's/^/H3_ARTIFACT_CHUNK /'
      printf 'H3_ARTIFACT_END %s\n' "$sha"
 fi
 touch "$m.verified"
 VERIFIED_NEW[$m]=1
 accepted_count=$((accepted_count+1))
 printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s official_root_unchanged\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
done
printf 'H3_CI_ORIGINAL_NATIVE_LOW_BANK89_ONE_UNIT_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 1
