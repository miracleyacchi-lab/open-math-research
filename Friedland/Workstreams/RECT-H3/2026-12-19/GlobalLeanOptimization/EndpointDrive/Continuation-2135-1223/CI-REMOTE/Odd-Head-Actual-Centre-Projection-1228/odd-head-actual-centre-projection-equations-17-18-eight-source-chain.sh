#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=actual_odd_three_head_all_centre_projection_and_eq17_eq18 official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz",
  "archive_bytes": 522552,
  "archive_sha256": "1c95193091c93602e526b35fc0da0692c8e451029a50a8f60f580a368c1e3060",
  "format": "base64_parts",
  "parts": [
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "bytes": 65537,
      "sha256": "51f42e7fa1ad05b9e4972b3350ee5fc9d3c378404545146b0256291d6c748b48",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "commit": "45dd029aa728390170e3b2bc62d5c081f7d034d4",
      "blob": "9446fa081b602cd2dda525a05d55bb7adc367efb"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "bytes": 65537,
      "sha256": "3675c851f08294e3a98c7cadf4cfb001f62fb73df653814c7b1079d360d39a89",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "commit": "76761d6fd43f3029d4df3e9d569c0108ffb06575",
      "blob": "b9b022e9a4972320c2c2b066872093fab82dee34"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "bytes": 65537,
      "sha256": "c5e3f735db8e0b3877c99393bebc9e915da19621ebd54dd507c45cdab880c40c",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "commit": "aa19acf6e0d2cf1c11e41495342696a517019eb4",
      "blob": "d0ae2a8e3ba6b669811ba8f1d2e942af28e60e02"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "bytes": 65537,
      "sha256": "f1093b11108f628415a5cf5960cf8e2dce6626429a1f8da812ce5d3e915ac0d9",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "commit": "71fe716662a57af375c64a28874add6585682c2f",
      "blob": "b101a0f7b4f52309065b720383b4fa01e8d9a568"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "bytes": 65537,
      "sha256": "3834f34a093113bac2c8322d8ec6fcbf8912359e20ff529226d26cfaee07dfed",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "commit": "b20b0b88378f0f76ca03f4bb8b6bbe307d16b86f",
      "blob": "f6451d6bcb7397ac22fb79449ea650b1ce05da93"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "bytes": 65537,
      "sha256": "696036d02d088ef4b0b14bb4b433ddf9ac8cd4b67871ce3bf8fd30ecd0221db6",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "commit": "491c2b690a212b1a36fadc6041d3b34a89ea2568",
      "blob": "11515e557025f0d4acfc74a915a10a0a5967452d"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "bytes": 65537,
      "sha256": "0dd8fa135922a091d739e6ba116be9a6729ec39b91eeef8db7f4ae7f083b8fa2",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "commit": "eb2e086a151c7ef666ea469d2ca111ed8b6fa3fd",
      "blob": "1bded58d7d2e3cb20fc916b896f17b8ed1534419"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "bytes": 65537,
      "sha256": "1a6f85ac3bc022e870f4aad661973cafcfd582033424496e742bd56efc3f6bcf",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "commit": "54a72bddea60fad56df67402dfe823ceb42f0859",
      "blob": "26a07135d9fe329e0bf2fb811fa047ca02270294"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "bytes": 65537,
      "sha256": "13b2cb744a597615854d28c1015b0b10d6d51bc9a18d0341680c145715d8a425",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "commit": "715c661de1ab4286ddbc8571e4aef8a73ccbfc99",
      "blob": "2174f91d83383c74b7605edb1d54295fceebc4bc"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "bytes": 65537,
      "sha256": "8e1ea901edb02ee39aa23e0bc2b342e911f080d1f460aca4556eeea49d6fbfd0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "commit": "0e2ce226b7a26a4d04393e739d8806652ee05178",
      "blob": "90e82882e18d9b525b76d8270251126e3d62e6b1"
    },
    {
      "name": "H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "bytes": 41377,
      "sha256": "2c98fba61821686762081e81974d6c23e6ffcdfe82f31c842f8fd39184be75b5",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Actual-Centre-Projection-1228/H3-CI-Odd-Head-Actual-Centre-Projection-Equation17-18-Eight-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "commit": "ed0971abe8355036a453b6d2bcbabe37aaa38051",
      "blob": "bf396c6f75377c927a96864be6b310a8e246629d"
    }
  ]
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
for a in manifest['archives']:
 b=decode(a)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as tr:
  for m in a['members']:
   raw=tr.extractfile(m['name']).read();assert len(raw)==m['bytes'] and sha(raw)==m['sha256'],m['module']
   assert re.fullmatch(r'[A-Za-z0-9_]+',m['module'])
   if m['module']==manifest['required_accepted_external_literal_module']:
    receipt=json.loads(tr.extractfile('./'+m['module']+'.acceptance.json').read())
    assert receipt['object_sha256']==m['sha256'] and receipt['source_sha256']==manifest['selected_literal_source_sha256']
    assert receipt['runner']==str(manifest['literal_accepted_run']) and receipt['script_sha256']==manifest['literal_script_sha256']
    for phase in ('strict','type','original-axioms','K'):
     assert 'exit=0' in tr.extractfile('./'+m['module']+'.'+phase+'.metrics').read().decode()
    assert 'replaying '+m['module'] in tr.extractfile('./'+m['module']+'.K.log').read().decode()
    assert all(not(set(x[1].replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for x in receipt['original_axioms'])
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']))
assert len(list(A.glob('*.olean')))==48
print('all_accepted_original_nonstandard_raws_exact=48')
assert manifest['old_nonstandard_raws']==48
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
root=P.cwd();c=root/'capsule/meta/standard-closure.tsv.gz';meta=json.loads((root/'capsule/meta/manifest.json').read_text())
assert hashlib.file_digest(c.open('rb'),'sha256').hexdigest()==meta['standard_closure_sha256']
paths=[P(x) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]+[P(os.environ['RUNTIME_LIB'])]
with gzip.open(c,'rt',newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
assert len(rows)==meta['standard_variants']==10362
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
rep=dict(scope='new_local_physical_head_source_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=q['source_sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.verified').is_file()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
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
printf 'H3_CI_ODD_HEAD_ACTUAL_CENTRE_CHAIN_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 8
