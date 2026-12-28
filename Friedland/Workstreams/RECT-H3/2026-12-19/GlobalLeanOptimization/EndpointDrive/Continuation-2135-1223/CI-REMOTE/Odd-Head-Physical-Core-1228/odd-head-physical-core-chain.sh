#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=original_odd_head_projective_owner_only official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz",
  "archive_bytes": 501776,
  "archive_sha256": "ea087f6c6d7ba02a67993d029ef9f8e04f3348b93f513ea02f307d8333aff696",
  "format": "base64_parts",
  "parts": [
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "bytes": 65552,
      "sha256": "d9eb9cf73329d49df6bade781fae3a82ec08ace2e088b89b58a88b0b992374f0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part00.b64.txt",
      "commit": "1c73a0164075f1223de4c15e90223a2bd89606bf",
      "blob": "feb22a7c2ab89ecc32ee9c5180c10d4b642ae417"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "bytes": 65552,
      "sha256": "5afa68c6df82ab659427709bfdc45754c5cb94edd7d76de3528796cd3d7bb842",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part01.b64.txt",
      "commit": "7c4ceb8a1f550e3d2581c29e6e5d6e0b1c9331fd",
      "blob": "0381ad68f54e473481dd5752c1bd6d7c821636aa"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "bytes": 65552,
      "sha256": "d43b5071f328ba12c6de8c4c2c9a066949431353f560fcd867dd2b9c19a8055e",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part02.b64.txt",
      "commit": "31dd964e3ab3bcc3ce606881da7b723ea0ab437d",
      "blob": "7184f5c5f0113cbbeed5651579b56fe171a532d8"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "bytes": 65552,
      "sha256": "de5cdf12550003a0ec4f35cf3b5b448dd18464b1386d965744ddb56d44f940b6",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part03.b64.txt",
      "commit": "25d9a22e54bc0b89d4a9b2991dda3e8d2e22deeb",
      "blob": "ed7e97ae592efd8e7bf30d6cbd0faa854c4c3d4a"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "bytes": 65552,
      "sha256": "1a66b48c20caf1dee9e9f72f3c27ddcb7824884bed7a2efc6c315d4cecf72677",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part04.b64.txt",
      "commit": "967a5f99e06ed74444fd1cd40a27e62cac275b0a",
      "blob": "ffaa48f34631384d2c36a7cbb045fdf4cbccff93"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "bytes": 65552,
      "sha256": "d6984c109425e310fed24175c33da0817f6d118f375340af40e234f2f679adf0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part05.b64.txt",
      "commit": "a85dcc879d8347876aec64610cb76f34312e90a8",
      "blob": "10b2df5683033bb2455ad692dbaf7d5178be993f"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "bytes": 65552,
      "sha256": "00a7f0dba31351d880549c0650b9b01c7a4f2d9c0496f58396b00d6adec28292",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part06.b64.txt",
      "commit": "2e9f1546ca6256b2b6b16c31601905352344b2ed",
      "blob": "f414ec0fc6340db89924bd825c4ecd62ed6187cf"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "bytes": 65552,
      "sha256": "ea59dca7f4cb74df33be70e68768ab16d181504406983b6d05e2aaca3ffd3ffa",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part07.b64.txt",
      "commit": "04201ba91aa0c0a67628a03abd3fe39ec839c6ba",
      "blob": "34834f0f1fd1d35585e7db82abd40e11d287a202"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "bytes": 65552,
      "sha256": "3586cefedb2ea297086328ed20f56455df0f6bbecb30ea73846c61b1cf824ef0",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part08.b64.txt",
      "commit": "b37234a807d722196671ca914fa42f48ab5d55b2",
      "blob": "9c7902207a398e6f95955c04be6f6936b8b1536d"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "bytes": 65552,
      "sha256": "e14bc592c767d78912f7a210c3020c3d875b7aab10f3df3da026f08e9f5d9c8f",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part09.b64.txt",
      "commit": "119ee086e979416674915b7c8a921a3b44786d58",
      "blob": "c8d8be4d03e0e4ce5172c0b060576eab75158e45"
    },
    {
      "name": "H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "bytes": 13680,
      "sha256": "8fdcef849255b3b1968ea5ec806a9936ffc335cfaa8aa4f9f419fa74e8ad95b5",
      "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Odd-Head-Physical-Core-1228/H3-CI-Odd-Head-Physical-Exact-Projective-Owner-Core-Five-UNVERIFIED-SOURCE-CAPSULE-Dec28.tar.xz.part10.b64.txt",
      "commit": "9af7af878e6b948e6aefcc900754d8d7d5811f5c",
      "blob": "f478f51ffdb3f0c44f68296bc9a45439479ef3c8"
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
   assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob'],q['path']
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
   (A/(m['module']+'.olean')).open('xb').write(raw)
 print('accepted_original_archive',a['name'],a['archive_sha256'],len(a['members']))
assert len(list(A.glob('*.olean')))==14
print('all_accepted_original_nonstandard_raws_exact=14')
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
assert len(rows)==meta['standard_variants']==10158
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
rep=dict(scope='new_local_physical_head_source_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=q['source_sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.olean').exists()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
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
 VERIFIED_NEW[$m]=1
 accepted_count=$((accepted_count+1))
 printf 'H3_CI_NEW_LOCAL_ACCEPTED %s %s official_root_unchanged\n' "$m" "$(sha256sum "$m.olean"|cut -d' ' -f1)"
done
printf 'H3_CI_ODD_HEAD_PHYSICAL_CORE_CHAIN_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 5
