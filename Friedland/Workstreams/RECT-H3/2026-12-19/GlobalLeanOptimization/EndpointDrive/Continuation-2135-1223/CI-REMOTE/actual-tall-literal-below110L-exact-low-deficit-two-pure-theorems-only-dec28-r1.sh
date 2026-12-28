#!/usr/bin/env bash
# One source capsule: exact physical odd-three-head coefficient field, not an official H3 root.
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-odd-head-core.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1; ML=0df444a360eaa60ab8c11dca51a86af692955474; LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'capsule=%s commit=%s path=%s expected_script_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"
printf 'lean=%s mathlib=%s execution_scope=exact_tall_literal_not_large_old_wide_critical_low_deficit_two_arithmetic_theorems official_acceptance=none\n' "$LVER" "$ML"
awk '/^MemAvailable:/{good=1; if($2<7500000)bad=1} END{exit(!good||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<10000000)}'
cd "$W"
cat > transport.json <<'JSON'
{
  "name": "H3-U4-Tall-Literal-Low-Deficit-Two-Exact-Arithmetic-Only-Source-Dec28.tar.xz",
  "archive_bytes": 13984,
  "archive_sha256": "a9c51c732bafac7fbcd3f215fbaaf830e172979f552ef5e65653baa94afc7442",
  "format": "inline_exact_base64",
  "parts": []
}
JSON
cat > exact-input.b64.txt <<'INPUT_B64'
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
INPUT_B64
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
assert transport['format']=='inline_exact_base64' and transport['parts']==[]
z=base64.b64decode((root/'exact-input.b64.txt').read_text())
assert len(z)==transport['archive_bytes'] and sha(z)==transport['archive_sha256']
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
assert len(list(A.glob('*.olean')))==manifest['old_nonstandard_raws']==0
print('all_accepted_original_nonstandard_raws_exact=0')
# Reconstruct exact compiled proof facet TSV from the immutable prior B-R3 source and
# the zero additional standard rows. No duplicated standard proof data.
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
assert len(old)==13800 and len(rows)==6795 and len(extra)==0
assert len({(q['module'],q['object_suffix']) for q in rows})==len(rows)
assert {q['module'] for q in rows}==need and len(need)==2265
rows=sorted(rows,key=lambda q:(q['module'],q['object_suffix']))
plain=('module\tobject_suffix\tbytes\tsha256\n'+''.join('\t'.join(q[x] for x in ('module','object_suffix','bytes','sha256'))+'\n' for q in rows)).encode()
assert sha(plain)==manifest['standard_closure_sha256']
(C/'meta/standard-closure.tsv').open('xb').write(plain)
print('exact_standard_rows_reconstructed_from_B_R3_with_no_extra_rows',len(rows),sha(plain))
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
assert len(rows)==meta['standard_variants']==6795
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
rep=dict(scope='new_original_high_external_budget_overlap_pure_integer_not_official_root',conditional_acceptance='strict exact_type original_axioms independent_K all accepted on this public runner; remote reader must read back/check artifact',module=m,source_sha256=q['source_sha256'],old_parents=[(x['module'],x['sha256']) for a in meta['archives'] for x in a['members']],earlier_new_objects={x['module']:sha(x['module']+'.olean') for x in meta['new_modules'] if x['module']!=m and P(x['module']+'.verified').is_file()},original_type_audits=q['audit_theorems'],original_axioms=[(n,a) for n,a in rows],object_sha256=sha(m+'.olean'),standard_closure_sha256=meta['standard_closure_sha256'],standard_closure_format=meta['standard_closure_format'],runner=os.environ.get('GITHUB_RUN_ID',''),capsule=os.environ['CAPSULE_ID'],script_sha256=os.environ['CAPSULE_SHA'],files={f:{'sha256':sha(f),'bytes':P(f).stat().st_size} for f in files})
P(m+'.acceptance.json').write_text(json.dumps(rep,indent=2)+'\n')
PY
 unit="$W/out-$m";mkdir "$unit"
 cp "$m.olean" "$m.lean" "Audit$m.lean" "OriginalAxioms$m.lean" "$m".*.log "$m".*.metrics "$m.acceptance.json" "$W/lean.version" "$unit/"
 (cd "$unit" && find . -type f -not -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS)
 filename="H3-CI-U4-Tall-Literal-Bound-${m}.tar.xz";tar -cJf "$W/$filename" -C "$unit" .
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
printf 'H3_CI_EXACT_WIDE_TALL_LITERAL_BELOW110L_PURE_BOUND_ACCEPTED=%s; official_acceptance=none\n' "$accepted_count"
test "$accepted_count" = 1
