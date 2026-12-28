#!/usr/bin/env bash
# One source capsule: actual original canonical even-and-odd high union, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-high-canonical-union.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=two_new_actual_high_canonical_consumers_same_guard_transport_serial_rate_aware_setup_R3_nat_only_seam_preflight official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
metric() { local phase=$1;shift; printf 'phase=%s\n' "$phase"; /usr/bin/time -f 'wall_seconds=%e peak_rss_kib=%M exit=%x' "$@"; }
metric lean_download timeout 300 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 280 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG"|sha256sum -c -
metric lean_unpack timeout 180 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH" LEAN_NUM_THREADS=1
lean --version | tee lean.version; grep -F "version $LVER," lean.version; command -v leanchecker
cat > H3R3NatSeamPreflight.lean <<'LEAN_SEAM_PREFLIGHT'
import Lean
private theorem exact_even_seam_arithmetic
    {a b c ell n : Nat} (ha : 48 ≤ a) (ab : a ≤ b)
    (shape : ell = a+b-2) (ce : c = 2*n) (cl : ell+5 ≤ c) :
    a+b=ell+2 ∧ 90≤ell ∧ ell+5≤2*n ∧ a+b+c-2=ell+2*n := by
  omega
LEAN_SEAM_PREFLIGHT
metric isolated_exact_new_nat_seam_preflight timeout 35 env -u LEAN_PATH -u LEAN_KERNEL_PATH lean -j1 -M850 -DwarningAsError=true -Ddebug.skipKernelTC=false H3R3NatSeamPreflight.lean
printf 'H3_R3_ISOLATED_EXACT_NAT_SEAM_PREFLIGHT_PASS\n'
cat > transport.json <<'JSON'
{
  "name": "H3-U4-Actual-145-Old-Physical-Even-Odd-Canonical-High-Union-Two-Only-New-Consumer-Units-R3-Actual-Nat-Seam-Context-Dec28.tar.xz",
  "archive_bytes": 60108,
  "archive_sha256": "c3fbd61e26128a35254529921d59cb4f13a172557081d0370556d8fe80e5f5d6",
  "format": "base64_parts",
  "parts": [
    {
      "commit": "ff860cda3fa447f9c759379addebe8beffd076b5",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U4-Actual-145-Old-Physical-Even-Odd-Canonical-High-Union-Two-Only-New-Consumer-Units-R3-Actual-Nat-Seam-Context-Dec28.tar.xz.b64.txt",
      "blob": "d45e956a8586cf5b1d9ceec44e2d0c960526e842",
      "bytes": 80145,
      "sha256": "8f793336120de429ecc130b1be2c4e97ab4d036284e738f5970580e984d7b4bf"
    }
  ]
}
JSON
# Only public immutable Git bytes are requested; no authentication, cache push or repository write.
python3 - <<'PY'
import base64,hashlib,io,json,re,tarfile,urllib.request,urllib.parse,urllib.error,time
from pathlib import Path as P
root=P.cwd();transport=json.loads((root/'transport.json').read_text());C=root/'capsule';C.mkdir();A=root/'accepted';A.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def fetch(q):
 assert re.fullmatch(r'[0-9a-f]{40}',q['commit']) and not q['path'].startswith('/') and '..' not in P(q['path']).parts
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['commit']+'/'+urllib.parse.quote(q['path'],safe='/')
 # Public server returned HTTP503 Backend.max_conn before any Lean proof.
 # This is one deliberately slower serial restore, never parallel or bypassed.
 # Only transient server overload or transport timeout can wait and retry.
 waits=[12,24,48,60]
 for attempt in range(len(waits)+1):
  time.sleep(1.2)
  try:
   req=urllib.request.Request(url,headers={'Connection':'close'})
   with urllib.request.urlopen(req,timeout=90) as res:b=res.read(q['bytes']+1)
   assert len(b)==q['bytes'] and sha(b)==q['sha256'],q['path']
   if 'blob' in q:assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
   return b
  except urllib.error.HTTPError as ex:
   if ex.code not in (502,503,504) or attempt==len(waits):raise
   print('PUBLIC_RAW_TRANSIENT_SERVER_OVERLOAD',ex.code,q['commit'],q['path'],'retry_wait_seconds',waits[attempt],flush=True)
   time.sleep(waits[attempt])
  except (urllib.error.URLError,TimeoutError,ConnectionError) as ex:
   if attempt==len(waits):raise
   print('PUBLIC_RAW_TRANSIENT_TRANSPORT',type(ex).__name__,q['commit'],q['path'],'retry_wait_seconds',waits[attempt],flush=True)
   time.sleep(waits[attempt])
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
for a in manifest['archives']:
 b=decode(a)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for m in a['members']:
   raw=tr.extractfile(m['name']).read();assert len(raw)==m['bytes'] and sha(raw)==m['sha256'],m['module']
   assert re.fullmatch(r'[A-Za-z0-9_]+',m['module'])
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']),flush=True)
assert len(list(A.glob('*.olean')))==manifest['old_nonstandard_raws']==145
print('all_accepted_original_nonstandard_raws_exact=145')
# Reconstruct exact compiled proof facet TSV from the immutable prior B-R3 source and
# the 69 additional original standard rows. No duplicated standard proof data.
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
assert len(old)==13800 and len(rows)==13869 and len(extra)==69
assert len({(q['module'],q['object_suffix']) for q in rows})==len(rows)
assert {q['module'] for q in rows}==need and len(need)==4623
rows=sorted(rows,key=lambda q:(q['module'],q['object_suffix']))
plain=('module\tobject_suffix\tbytes\tsha256\n'+''.join('\t'.join(q[x] for x in ('module','object_suffix','bytes','sha256'))+'\n' for q in rows)).encode()
assert sha(plain)==manifest['standard_closure_sha256']
(C/'meta/standard-closure.tsv').open('xb').write(plain)
print('exact_standard_rows_reconstructed_from_B_R3_with_69_original_extra_rows',len(rows),sha(plain))
PY
(cd capsule && sha256sum -c SHA256SUMS)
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
assert len(rows)==meta['standard_variants']==13869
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
rep=dict(scope='two_new_canonical_actual_high_paid_union_and_exact_generic_guard_transport_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=q['source_sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.verified').is_file()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],standard_closure_format=meta['standard_closure_format'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PY
 unit="$W/out-$m";mkdir "$unit"
 cp "$m.olean" "$m.lean" "Audit$m.lean" "OriginalAxioms$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$unit/"
 (cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
 filename="H3-CI-U4-High-Canonical-Union-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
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
printf 'H3_CI_FINAL_ACTUAL_EVEN_ODD_CANONICAL_HIGH_UNION_TWO_NEW_UNITS_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 2
