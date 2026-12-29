#!/usr/bin/env bash
# v133 actual 12/18 accepted; only 440 selector first missing fixed Ring Basic, 113 exact stored witness chunks split, old771 Grid-scope consumer. No old12 proof replay.
# All old accepted raw with exact hash, load-only. No pure5 rerun, no additional numerical search.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fb-d0-r2-pure9-shared-standard-exact-old12'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-current-narrow-phase.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic_Ring lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<7000000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
emit_verified_return() {
  local a="$1" n="$2" bytes sha p ps pn pc
  bytes=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1)
  if (( bytes<=1048576 ));then
    printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$bytes" "$sha"
    base64 -w 3000 "$a" | sed 's/^/H3_ARTIFACT_CHUNK /'
    printf '\nH3_ARTIFACT_END %s\n' "$sha"
  else
    # Numbered pieces (600,000 bytes or less), ordered and aggregate checked.
    split -b 600000 -d -a 3 "$a" "$a.part"
    local -a parts=("$a".part[0-9][0-9][0-9])
    pc=${#parts[@]}
    [[ "$pc" -ge 2 ]]
    [[ "$(cat "${parts[@]}" | sha256sum | cut -d' ' -f1)" == "$sha" ]]
    printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$n" "$bytes" "$sha" "$pc"
    for p in "${parts[@]}"; do
      ps=$(sha256sum "$p"|cut -d' ' -f1);pn=$(wc -c < "$p")
      (( pn<=600000 && pn>0 ))
      printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$p")" "$pn" "$ps"
      base64 -w 3000 "$p" | sed 's/^/H3_ARTIFACT_CHUNK /'
      printf '\nH3_ARTIFACT_END %s\n' "$ps"
    done
    printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$n" "$sha" "$pc"
  fi
}


# Exact independent R2/pure9 shared hydration. R3 physical lineage intentionally excluded.
export W LVER ML LDIG
printf "%s\n" "immutable_original_launchers_sha256 8b43a81d931c845ada674066e6f70c0fe0fdfa4a476ce9a396cfbe69ba195f97 7e0a3261260ca9662e6fe3b5ab03efdaa7936f3dce4fee5342c7fc479bd4c6a6" >> fixed-pins.log
cat > source-transport-r2.json <<'R2_DATA'
{
  "archive": "H3-FB-D0-v133-Observed-Ring-Basic-Only-440-Original-Scalar-And-113-Exact-Split-R2-SOURCE-ONLY-Dec29.tar.xz",
  "bytes": 15120,
  "sha256": "163b45447b3a10dcc489780c6806cced23a5a9125519113d636fcf50084feeff",
  "text_name": "H3-FB-D0-v133-Observed-Ring-Basic-Only-440-Original-Scalar-And-113-Exact-Split-R2-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
  "text_bytes": 20161,
  "text_sha256": "cde298696e90d4b31fcfc8e0268236a67caf38f8b0d03e0c21591d0ecebdc52b",
  "text_blob": "fd9aef4a1f3f514f7f73e0c37c7d6133aeebf0e4"
}
R2_DATA
python3 - <<'SOURCE_VERIFY' | tee source-capsule-R2-check.log
from pathlib import Path as P
import hashlib,base64,io,tarfile,json,os,subprocess,re
H=lambda b:hashlib.sha256(b).hexdigest()
m=json.load(open('source-transport-r2.json'));c=os.environ['CAPSULE_COMMIT'];assert re.fullmatch(r'[0-9a-f]{40}',c)
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
p=P(m['text_name']);subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90','https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+prefix+m['text_name'],'-o',str(p)],check=True)
t=p.read_bytes();assert H(t)==m['text_sha256'] and len(t)==m['text_bytes']
b=base64.b64decode(t.strip(),validate=True);assert H(b)==m['sha256'] and len(b)==m['bytes']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 for f in z:
  assert f.isfile() and len(P(f.name).parts)==1 and not P(f.name).is_absolute() and '..' not in P(f.name).parts and not P(f.name).exists()
  P(f.name).write_bytes(z.extractfile(f).read())
subprocess.run(['sha256sum','-c','CAPSULE-SHA256SUMS'],check=True)
assert len(json.load(open('new-slice113-split-stage-plan.json'))['stages'])==8
assert len(json.load(open('old-v133-11-needed-receipts-restore-only.json')))==11
print('EXACT_SOURCE_R2_113_SPLIT_8_GUARDED',m['sha256'])
SOURCE_VERIFY
cp R2-old-original-and-v133-accepted-raw-pins.json exact-flex-core-parent-and-donor-pins.json
mkdir "$W/pure9"
(
 trap - EXIT
 cd "$W/pure9"
cat > source-transport.json <<'D0_DATA'
{
  "archive": "H3-FB-D0-Exact-Native7195-Seven-Tag-Forward-Flex-Pure-Cover-Nine-New-Modules-Twelve-Old-Parents-SOURCE-ONLY-Dec29.tar.xz",
  "bytes": 103208,
  "sha256": "703f2af486da58b0f35b1fbda3612a5ea18db1096f561a3bfc69ef7cabb85bb7",
  "text_name": "H3-FB-D0-Exact-Native7195-Seven-Tag-Forward-Flex-Pure-Cover-Nine-New-Modules-Twelve-Old-Parents-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
  "text_bytes": 137613,
  "text_sha256": "8c4f8cdd2d78692caeb40dab5890a7ecae0d033bad222f0417d9400e0d1586a5",
  "text_blob": "4eee5ce9e9bafe530e8cda075a3c327b468b8984"
}
D0_DATA
python3 - <<'SOURCE_VERIFY' | tee source-capsule-member-check.log
from pathlib import Path as P
import hashlib,base64,io,tarfile,json,os,subprocess,re
H=lambda b:hashlib.sha256(b).hexdigest()
m=json.load(open('source-transport.json'));c=os.environ['CAPSULE_COMMIT'];assert re.fullmatch(r'[0-9a-f]{40}',c)
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+prefix+m['text_name'];p=P(m['text_name'])
subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
t=p.read_bytes();assert len(t)==m['text_bytes'] and H(t)==m['text_sha256']
b=base64.b64decode(t.strip(),validate=True);assert len(b)==m['bytes'] and H(b)==m['sha256'];P(m['archive']).write_bytes(b)
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 for f in z:
  assert f.isfile() and not P(f.name).is_absolute() and len(P(f.name).parts)==1 and '..' not in P(f.name).parts and not P(f.name).exists(),f.name
  P(f.name).write_bytes(z.extractfile(f).read())
subprocess.run(['sha256sum','-c','SHA256SUMS'],check=True)
q=json.load(open('exact-two-root-old-pure-parent-closure.json'));assert len(q['modules'])==len(q['archive_pins'])==12
assert len(json.load(open('nine-module-exact-new-stage-plan.json')))==9
v=P('exact-2187-standard-proof-facets-pins.tsv').read_bytes();assert H(v)=='f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd'
print('EXACT_SOURCE_PACK_9_NEW_12_PRIOR_LOAD_ONLY',m['sha256'])
SOURCE_VERIFY
mkdir donors
python3 - <<'FETCH'|tee all-native-flex-original-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re,time
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('exact-flex-core-parent-and-donor-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
     assert r.status==200;q=r.read(2400000);assert len(q)<2400000
    return base64.b64decode(b''.join(q.split()),validate=True)
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(2**attempt)
 if p.get('donor'):
  pieces=[]
  for part in p['parts']:
   raw=get(part['file']);assert len(raw)==part['bytes'] and H(raw)==part['sha'];pieces.append(raw)
  b=b''.join(pieces);assert len(b)==591852
 else:b=get(p['file'])
 assert H(b)==p['sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  if 'accept' in p:assert p['marker'] in t.extractfile(p['accept']).read().decode()
  for n,h in p.get('source',{}).items():assert H(t.extractfile(n).read())==h
  if p.get('donor'):assert len(t.extractfile('Flex40.lean').read())==24877 and H(t.extractfile('Flex40.lean').read())==p['source_sha']
  for n,h in p['raw'].items():
   raw=t.extractfile(n).read();assert H(raw)==h
   if p.get('donor'):
    assert n=='Flex40.olean' and len(raw)==2250728
    pathlib.Path('donors/'+n).write_bytes(raw)
   else:pathlib.Path(n).write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
)
# The 12 pure9 raw objects were fetched once from exactly their accepted original archives.
# Link only those actual bytes; never combine non-standard import search paths.
python3 - <<'CHECK_RESTORE_SUBSET' | tee shared-12-old-custody.log
from pathlib import Path as P
from hashlib import file_digest
import json,os
p=P('pure9');a=json.load(open('exact-flex-core-parent-and-donor-pins.json'));b=json.load(open(p/'exact-flex-core-parent-and-donor-pins.json'))
key=lambda x:(x['commit'],x['file'],x['sha'])
am={key(x):x for x in a};bm={key(x):x for x in b}
assert len(a)==len(am)==43 and len(b)==len(bm)==12
assert set(bm)<=set(am) and all(am[k]==x for k,x in bm.items())
only=[x for x in a if key(x) not in bm];assert len(only)==31
seen=set()
for x in b:
 assert not x.get('donor')
 for n,h in x['raw'].items():
  assert P(n).name==n and n.endswith('.olean') and n not in seen
  seen.add(n);src=p/n;dst=P(n)
  assert src.is_file() and not dst.exists()
  assert file_digest(src.open('rb'),'sha256').hexdigest()==h
  os.link(src,dst)
  assert os.path.samefile(src,dst)
  print('EXACT_SHARED_OLD_RAW_LOAD_ONCE',n,h)
assert len(seen)==12
for x in only:
 assert not (seen&set(x['raw']))
P('R2-only-parent-pins.json').write_text(json.dumps(only,indent=2)+'\n')
print('EXACT_ARCHIVE_PIN_SUBSET',len(b),len(a),'R2-only',len(only),'R3 excluded')
CHECK_RESTORE_SUBSET
mkdir donors
# An R2-specific raw restore failure must not prevent pure9 using its own 12.
set +e
(
 set -euo pipefail
 trap - EXIT
python3 - <<'FETCH'|tee r2-only-native-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re,time
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('R2-only-parent-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
     assert r.status==200;q=r.read(2400000);assert len(q)<2400000
    return base64.b64decode(b''.join(q.split()),validate=True)
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(2**attempt)
 if p.get('donor'):
  pieces=[]
  for part in p['parts']:
   raw=get(part['file']);assert len(raw)==part['bytes'] and H(raw)==part['sha'];pieces.append(raw)
  b=b''.join(pieces);assert len(b)==591852
 else:b=get(p['file'])
 assert H(b)==p['sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  if 'accept' in p:assert p['marker'] in t.extractfile(p['accept']).read().decode()
  for n,h in p.get('source',{}).items():assert H(t.extractfile(n).read())==h
  if p.get('donor'):assert len(t.extractfile('Flex40.lean').read())==24877 and H(t.extractfile('Flex40.lean').read())==p['source_sha']
  for n,h in p['raw'].items():
   raw=t.extractfile(n).read();assert H(raw)==h
   if p.get('donor'):
    assert n=='Flex40.olean' and len(raw)==2250728
    pathlib.Path('donors/'+n).write_bytes(raw)
   else:pathlib.Path(n).write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
)
r2_raw_rc=$?
set -e
cat pure9/all-native-flex-original-parent-raw-check.log r2-only-native-parent-raw-check.log > all-native-flex-original-parent-raw-check.log
printf 'COMBINED_R2_ONLY_RAW_RESTORE_EXIT %s\n' "$r2_raw_rc"
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && env -u LEAN_PATH -u LEAN_KERNEL_PATH lake env printenv LEAN_PATH);test -n "$LP"
export LP
python3 - <<'VALIDATE_ACTUAL_LAKE_PATH_COMPONENTS' | tee actual-Lake-standard-path-components.log
from pathlib import Path as P
import os
w=P(os.environ['W']).resolve();math=(w/'mathlib').resolve();rt=(w/('lean-'+os.environ['LVER']+'-linux')).resolve()
optional=(math/'.lake/packages/Cli/.lake/build/lib/lean').resolve()
parts=os.environ['LP'].split(':')
assert parts and all(parts),'empty LEAN_PATH component from clean Lake producer'
for i,x in enumerate(parts):
 p=P(x);assert p.is_absolute(),('nonabsolute Lake path',i,x)
 q=p.resolve();assert q.is_relative_to(math) or q.is_relative_to(rt),('unexpected Lake path',i,str(q))
 print('ACTUAL_LAKE_STANDARD_PATH_COMPONENT',i,str(q),'exists_dir='+str(q.is_dir()),flush=True)
 if not q.is_dir():
  assert q==optional and not q.exists(),('unexpected missing or non-directory Lake component',i,str(q))
  print('OBSERVED_OPTIONAL_CLI_PATH_MISSING_PENDING_REQUIRED_FACET_HASH_PROOF',str(q),flush=True)
VALIDATE_ACTUAL_LAKE_PATH_COMPONENTS
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
r2_std_rc=125
if test "$r2_raw_rc" = 0; then
 set +e
 (
  set -euo pipefail
  trap - EXIT
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
FCT
)
 r2_std_rc=$?
 set -e
fi
printf 'COMBINED_R2_2601_STANDARD_EXIT %s\n' "$r2_std_rc"
export r2_std_rc
r2_snapshot_rc=125
if test "$r2_std_rc" = 0; then
 set +e
 python3 - <<'RECORD_VERIFIED_STD_IDENTITIES' | tee shared-standard-file-identity-check.log
from pathlib import Path as P
import os,json
w=P(os.environ['W']).resolve()
roots=[P(q) for q in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':') if q]
out={}
for row in (w/'complete-2601-proof-facets-pins.tsv').read_text().splitlines():
 h,z,n=row.split('\t')
 f=next((d/n for d in roots if (d/n).is_file()),None)
 assert f and f.stat().st_size==int(z) and f.resolve().is_relative_to(w/'mathlib'),n
 q=f.stat();out[n]=[str(f.resolve()),q.st_dev,q.st_ino,q.st_size,q.st_mtime_ns,q.st_ctime_ns]
assert len(out)==2601
(w/'shared-standard-2601-file-identities.json').write_text(json.dumps(out,sort_keys=True)+'\n')
print('ACTUAL_HASH_VERIFIED_2601_RESOLVED_STANDARD_FILE_IDENTITIES',len(out))
RECORD_VERIFIED_STD_IDENTITIES
 r2_snapshot_rc=$?
 set -e
fi
export r2_snapshot_rc
# Filter the actual R2 standard path for pure9. Do not include W or R2 research parents.
python3 - <<'ISOLATE_STD' | tee pure9-exact-standard-path-isolation.log
from pathlib import Path as P
from hashlib import file_digest
import os,json
w=P(os.environ['W']).resolve();math=(w/'mathlib').resolve();runtime=(w/('lean-'+os.environ['LVER']+'-linux')).resolve()
rtlib=(runtime/'lib/lean').resolve();optional=(math/'.lake/packages/Cli/.lake/build/lib/lean').resolve()
parts=os.environ['LP'].split(':');assert parts and all(parts),'empty clean Lake path component'
paths=[];missing=[]
for i,x in enumerate(parts):
 p=P(x);assert p.is_absolute(),('nonabsolute Lake path',i,x)
 q=p.resolve();assert q.is_relative_to(math) or q.is_relative_to(runtime),('unexpected Lake path',i,str(q))
 print('PURE9_EXACT_STANDARD_PATH_COMPONENT',i,str(q),'exists_dir='+str(q.is_dir()),flush=True)
 if not q.is_dir():
  assert q==optional and not q.exists(),('unexpected missing or non-directory Lake component',i,str(q))
  missing.append(q)
 else:
  if q not in paths:paths.append(q)
assert paths and rtlib.is_dir()
if rtlib not in paths:paths.append(rtlib)
def pinned_table(p,sha,num,bytes_total):
 assert file_digest(p.open('rb'),'sha256').hexdigest()==sha,p
 ans={}
 for ln in p.read_text().splitlines():
  h,z,n=ln.split('\t');assert n not in ans
  assert n.split('/')[0]!='Cli' and not n.split('/')[0].startswith('Cli.olean'),('Cli required',n)
  ans[n]=(h,int(z))
 assert len(ans)==num and sum(z for _,z in ans.values())==bytes_total
 return ans
b=pinned_table(w/'pure9/exact-2187-standard-proof-facets-pins.tsv','f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd',2187,484165952)
# Only permit the exactly known missing optional package path after proving
# the required standard closure excludes Cli and the actual required bytes pass.
if os.environ['r2_std_rc']=='0':
 a=pinned_table(w/'complete-2601-proof-facets-pins.tsv','29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c',2601,569045864)
 assert all(a[n]==v for n,v in b.items())
 # R2 actual full facet SHA pass is already in this run. Do not rehash it.
 print('ACTUAL_2601_HASH_VERIFIED_AND_2187_EXACT_SUBSET_NO_CLI',flush=True)
else:
 # R2-specific raw or standard failure must not prevent pure9. Verify only the
 # exact required 2187 now; save same-file identities so pure9 does not repeat it.
 ident={}
 for n,(h,z) in b.items():
  q=next((d/n for d in paths if (d/n).is_file()),None)
  assert q and q.resolve().is_relative_to(math) and q.stat().st_size==z,n
  assert file_digest(q.open('rb'),'sha256').hexdigest()==h,n
  st=q.stat();ident[n]=[str(q.resolve()),st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns]
 assert len(ident)==2187
 (w/'pure9-preverified-standard-2187-file-identities.json').write_text(json.dumps(ident,sort_keys=True)+'\n')
 print('ACTUAL_2187_HASH_VERIFIED_DIRECTLY_NO_CLI',flush=True)
if missing:
 assert all(q==optional for q in missing)
 print('EXACT_OPTIONAL_CLI_PATH_OMISSION_VALIDATED_BY_REQUIRED_FACETS',len(missing),str(optional),flush=True)
else: print('NO_OPTIONAL_CLI_PATH_OMISSION_NEEDED',flush=True)
(w/'pure9-standard-path.txt').write_text(':'.join(map(str,paths))+'\n')
ISOLATE_STD
# R2 math is unchanged from its actual immutable source launcher.
# The subshell status is captured separately; pure9 continues even after R2 failure.
r2_rc=125
if test "$r2_raw_rc" = 0 && test "$r2_std_rc" = 0; then
 set +e
 (
 set -euo pipefail
 trap - EXIT
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD

run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo || return 1
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log source-transport-r2.json source-capsule-R2-check.log exact-missing-standard-source-SHA256SUMS exact-missing-standard-12-facets.tsv)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
(
 cd mathlib
 sha256sum -c ../exact-missing-standard-source-SHA256SUMS
)
python3 - <<'OLD_NEW_LOAD_ONLY'
from pathlib import Path as P
import hashlib,json
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
m=json.load(open('old-v133-11-needed-receipts-restore-only.json'))
assert len(m)==11
for a in m:
 for n,h in a['raw'].items():assert H(P(n))==h;print('V133_OLD11_RESTORE_ONLY',n,h)
old={q.split('\t')[2]:q for q in P('complete-2601-proof-facets-pins.tsv').read_text().splitlines()}
rows=P('exact-missing-standard-12-facets.tsv').read_text().splitlines();assert len(rows)==12
for q in rows:assert old[q.split('\t')[2]]==q
print('EXACT_RING_BASIC_NORMNUM_PROVIDER_FACETS_12_MATCH_ALREADY_CHECKED_2601')
OLD_NEW_LOAD_ONLY
u5_four_flow_data_440() {
  local U5SEL=U5ExactOriginalFourFlowAndFreeDataSelectedDec29
  local U5ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
  export U5ROOT
  cat > U5exact440DataTransport.json <<'U5_META'
{
  "archive": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz",
  "archive_bytes": 3130632,
  "archive_sha256": "2714778afba6adeac563bff5bbc70bdb61d07185a0d0d65bf0bf42a844dec001",
  "parts": [
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part00.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "5dbe65e58115baab86492c479840331fb5a166df0ea2e31d9614dfa39d871d08",
      "text_bytes": 666669,
      "text_sha256": "c6bf8c98889d2f4ebf056fb71d42d8d0fb3e2b501ec1688efa2783f57314ea80"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part01.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "18a5f2c4c427afc8695f0f9e4351d17f0db01ed2f3a7fcb8103c0f78d9d49163",
      "text_bytes": 666669,
      "text_sha256": "6b6d7ee8a5e6f8a955dcacde84c6518ee5ccc8859fa5cca2a09a25d4ef0c7c1b"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part02.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "2a2da48663b160b0bb6bc6b7afece9916a1712b3d06c56cb227f17a7a7f16cce",
      "text_bytes": 666669,
      "text_sha256": "a4093d77f06a71d599a9b6201c58535de85fb82c8e7345d525fa3ed520ced2b0"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part03.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "5ec1ccce71aa85d5fbbc2d5ff2142a727145e3ce6e46fa080dc2a2a6b95bde60",
      "text_bytes": 666669,
      "text_sha256": "6f6775e77fd2a714a1f793b1bb193a5865084bf2ccaada9f53a3756efe145866"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part04.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "2b93dcbdcd7890303d531650066365633c93bec6f5db11ab9b477f516559c838",
      "text_bytes": 666669,
      "text_sha256": "53c3ef5922cf0cb1c4663875be1ebe69c72a724f6f3758da3472174f8e235afc"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part05.b64.txt",
      "raw_bytes": 500000,
      "raw_sha256": "c60d51f7d6edbbbb320e1d00ecc464e3f8d8eec47b7ee6972a0c34e811cdfb2b",
      "text_bytes": 666669,
      "text_sha256": "fb9e74acde99c12693a463c9329ab887f780ea659b1dad5ced7ce9c76f36542f"
    },
    {
      "path": "H3-FB-D0-440-True-Original-FreeFrame-Data-Only-Exact-Scalar-Selector-Six-Original-Providers-Three-New-Source-Units-Dec29.tar.xz.part06.b64.txt",
      "raw_bytes": 130632,
      "raw_sha256": "ddddd5ed88481635e527681f395d88298e769f03b220b7bede618dbf7381ac78",
      "text_bytes": 174177,
      "text_sha256": "f1ca1f8efbf1dddb26ca21888b28496f329aa5cf3a57754380f1d3ecb1eac52b"
    }
  ],
  "Git_data_commit": "0579ef49b6da62679195ef16dbfcfdaa9bb771f3",
  "prior_UWC_raw": "9a5f0a92ddcea9aed3b4e8410528ff16537662dfd7f3824ed39373ef8d1499b2",
  "prior_pure_base_raw": "373f1b2e6420ac49b499b127001887c74524b7ba978e73de0fe34bd9eca68b5d",
  "prior_literal440_raw": "5633ac3490a5c6ff1b67bec08855bf23559a1f20fb4587c228932cbd97746da1",
  "status": "source only; runner inactive until exact original 440 table actually K accepted"
}
U5_META
  # Only exact K receipts of the real phase arrays and the literal440 are admitted.
  python3 - <<'U5_PRIOR' || return 1
import hashlib,pathlib,os,json
m=json.load(open('U5exact440DataTransport.json'))
for mod,key in [
 ('ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29','prior_UWC_raw'),
 ('PureOriginalZeroDFourFrameAlternativeWithActualFinitePhaseArraysDec28','prior_pure_base_raw'),
 ('PureOnlyTheFourHundredFortyAdditionalNarrowD0CandidatesPayAllActualFourFrameNumericReceiptsDec28','prior_literal440_raw')]:
 expected=m[key];assert len(expected)==64 and all(x in '0123456789abcdef' for x in expected),key
 p=next((pathlib.Path(q)/(mod+'.olean') for q in os.environ['LEAN_PATH'].split(':') if (pathlib.Path(q)/(mod+'.olean')).is_file()),None)
 assert p and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==expected,(mod,expected)
 print('U5 440 actual exact accepted load-only',mod,expected)
U5_PRIOR
  python3 - <<'U5_TRANSPORT' | tee U5exact440DataTransport.log || return 1
import json,pathlib,hashlib,base64,os,subprocess,tarfile
m=json.load(open('U5exact440DataTransport.json'));H=lambda d:hashlib.sha256(d).hexdigest()
commit=os.environ['CAPSULE_COMMIT'] if m['Git_data_commit']=='SAME_AS_VERIFIED_CAPSULE_COMMIT' else m['Git_data_commit'];assert len(commit)==40 and all(x in '0123456789abcdef' for x in commit)
dest=pathlib.Path('u5-original-four-data-selected');dest.mkdir()
parts=[]
for x in m['parts']:
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+os.environ['U5ROOT']+'/'+x['path']
 p=dest/x['path'];subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
 t=p.read_bytes();assert len(t)==x['text_bytes'] and H(t)==x['text_sha256'],p
 d=base64.b64decode(t.strip(),validate=True);assert len(d)==x['raw_bytes'] and H(d)==x['raw_sha256']
 parts.append(d)
d=b''.join(parts);assert len(d)==m['archive_bytes'] and H(d)==m['archive_sha256']
p=dest/m['archive'];p.write_bytes(d)
with tarfile.open(p) as z:
 for x in z:
  q=pathlib.PurePosixPath(x.name);assert not q.is_absolute() and '..' not in q.parts and (x.isfile() or x.isdir()),q
 z.extractall(dest,filter='data')
subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=dest,check=True)
r=json.load(open(dest/'raw-providers-pinned.json'));assert len(r['raw_members'])==6
for x in r['raw_members']:
 p=dest/'raw'/x['file'];assert len(p.read_bytes())==x['bytes'] and H(p.read_bytes())==x['sha256'],p
 print('U5 original physical provider',x['module'],x['sha256'])
(dest/'raw-exact-absolute-paths.txt').write_text(''.join(str((dest/line).resolve())+'\n' for line in (dest/'raw-providers-relative.txt').read_text().splitlines()))
print('U5 6 exact original raw provider members; old geometry not imported')
U5_TRANSPORT
  local Q="$PWD/u5-original-four-data-selected"
  test ! -f "$U5SEL.olean" || return 1
  # Actual v133 selector reached known original 11 declarations then failed
  # on NormNum.IsNat.of_raw. The single original fixed standard module
  # Ring.Basic includes Ring.Common, NormNum.Basic and Result, covering all
  # 20 observed external Mathlib theorem boundary names. Keep old data intact.
  test "$(cat "$Q/base-actual-accepted-original-UWC.txt")" = ActualOriginalFlex40FourSameOwnerArraysEqualPurePhaseDec29 || return 1
  cp "$Q/base-actual-accepted-original-UWC.txt" U5BaseWithOnlyRequiredRingBasicDec29.txt
  printf 'Mathlib.Tactic.Ring.Basic\n' >> U5BaseWithOnlyRequiredRingBasicDec29.txt
  if ! /usr/bin/time -f 'selector_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.selector.metrics" timeout 180 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$Q/ReplayOnlyExactOriginalFourFlowAndFreeDataDeclarationsDec29.lean" "$PWD/U5BaseWithOnlyRequiredRingBasicDec29.txt" "$Q/raw-exact-absolute-paths.txt" "$Q/requested-exact-original-numeric-declarations.txt" "$PWD/$U5SEL.olean" > "$U5SEL.selector.log" 2>&1; then
    cat "$U5SEL.selector.metrics" "$U5SEL.selector.log"; return 1
  fi
  # All actual original selected requested types/bodies were compared inside doCheck=true runner.
  python3 - <<'U5_FINAL_EXACT' || return 1
import pathlib,re
q=pathlib.Path('u5-original-four-data-selected')
expected=set((q/'requested-exact-original-numeric-declarations.txt').read_text().splitlines());assert len(expected)==11
log=pathlib.Path('U5ExactOriginalFourFlowAndFreeDataSelectedDec29.selector.log').read_text()
actual=re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',log,re.M)
assert len(actual)==len(expected) and set(actual)==expected
selected=set(re.findall(r'^SELECTED_ORIGINAL (\S+)$',(q/'actual-numeric-closure-names-only.log').read_text(),re.M))
new=set(re.findall(r'^ACTUAL_DO_CHECK_ORIGINAL (\S+) ',log,re.M));assert len(selected)==22 and new<=selected and len(new)>0
assert not re.search(r'(^|\s)(error:|warning:|PANIC|sorryAx)',log)
print('U5 exact targets',len(actual),'new original kernel checked declarations',len(new),'known original raw closure',len(selected))
U5_FINAL_EXACT
  if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.kernel.metrics" timeout 180 leanchecker -v "$U5SEL" > "$U5SEL.kernel.log" 2>&1;then
    cat "$U5SEL.kernel.metrics" "$U5SEL.kernel.log";rm -f "$U5SEL.olean";return 1
  fi
  grep -Fx "replaying $U5SEL" "$U5SEL.kernel.log" || return 1
  if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$U5SEL.kernel.log";then return 1;fi
  local TARGETS="$Q/requested-exact-original-numeric-declarations.txt"
  {
    echo "import $U5SEL"
    while read -r n; do printf '#print axioms %s\n' "$n"; done < "$TARGETS"
  } > "Audit$U5SEL.lean"
  if ! /usr/bin/time -f 'raw_exact_named_axioms_s=%e peak_rss_kib=%M exit=%x' -o "$U5SEL.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true "Audit$U5SEL.lean" > "$U5SEL.type-axioms.log" 2>&1;then return 1;fi
  mapfile -t u5targets < "$TARGETS"
  python3 audit-standard-named.py "$U5SEL.type-axioms.log" "${u5targets[@]}" || return 1
  printf 'U5 ORIGINAL 11 EXACT RAW TYPES/BODIES DO_CHECK STD3 INDEPENDENT_K; no Grid claim; raw=%s\n' "$(sha256sum "$U5SEL.olean"|awk '{print $1}')" | tee "$U5SEL.acceptance.log"
  cat "$U5SEL.selector.metrics" "$U5SEL.type.metrics" "$U5SEL.kernel.metrics"
  local A=H3-FB-D0-U5-Actual-Original-440-Selected-Scalar-Data-11-Exact-Raw-Types-Bodies-Independent-K-Dec29.tar.xz
  (
   local stage="$PWD/u5-selected-four-data-actual-receipt";mkdir "$stage"
   cp "$U5SEL.olean" "$U5SEL.selector.log" "$U5SEL.selector.metrics" "$U5SEL.kernel.log" "$U5SEL.kernel.metrics" "$U5SEL.type-axioms.log" "$U5SEL.type-axioms.json" "$U5SEL.type.metrics" "$U5SEL.acceptance.log" "Audit$U5SEL.lean" U5exact440DataTransport.{json,log} "$stage/"
   cp "$Q/ReplayOnlyExactOriginalFourFlowAndFreeDataDeclarationsDec29.lean" "$Q/raw-providers-pinned.json" "$Q/requested-exact-original-numeric-declarations.txt" "$stage/"
   cd "$stage";sha256sum * > SHA256SUMS;sha256sum -c SHA256SUMS;tar -cJf "../$A" *
  ) || return 1
  emit_verified_return "$A" "$A" || return 1
  touch "$U5SEL.actual-K-accepted"
  local names=(
    U5ActualZeroBaselineOriginalFourFlowAndFreeFrameDataOnlyDec29
    U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29
    U5EveryAdditionalNarrowD0FourFrameNumericPointPaysExactOriginalFreeScopeDec29
  )
  for n in "${names[@]}"; do cp "$Q/$n.lean" "$Q/Audit$n.lean" .; done
  run_stage "${names[0]}" "H3-FB-D0-U5-Original-Four-Frame-Data-Only-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.actualZeroBaselineDegreeFloorAndCapDec28 RectangularH3.V24Central.zeroBaselineOriginalFourDataDec28 || return 1
  test -f "${names[0]}.actual-K-accepted" || return 1
  run_stage "${names[1]}" "H3-FB-D0-U5-Actual-Four-Frame-Data-From-Same-Numeric-Phase-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.actualZeroFourDataFromFixedOriginalNumericPhaseDec29 || return 1
  test -f "${names[1]}.actual-K-accepted" || return 1
  run_stage "${names[2]}" "H3-FB-D0-U5-440-Exact-Original-Free-Scope-Receipts-Strict-K-Dec29.tar.xz" RectangularH3.V24Central.every_new_narrow_D0_four_frame_numeric_point_pays_original_scopeFree48_dec29 || return 1
}

test ! -e "U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean"
cat > 'U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' <<'U5_EXACT_SOURCE'
import U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29
import PureAll771OldFreeD0PointReceiptsFromSameOriginalFourFrameNumericCheckDec29
open RectangularH3 RectangularH3.Backwards107
open H3PureOriginalZeroDFourFrameAlternativeDec28
namespace RectangularH3.V24Central

/-- The old direct FreeTest48 hits need no new geometry: the same actual
original four-data receiver certifies all of them on their own rank. -/
theorem every_old_free_D0_point_pays_original_scopeFree48_dec29
 (a t u m:Nat)(p:(a,t,u,m)∈actualOldFreeD0Points)
 (hr:expected a (2*m) (L a (2*m)+t)=a*m+u):
 scopeFree48 a (2*m) (L a (2*m)+t) :=
 actualZeroFourDataFromFixedOriginalNumericPhaseDec29 a t u m
   (each_old_free_D0_point_pays_same_original_numeric_four_frame_receipts a t u m p) hr

end RectangularH3.V24Central
#print axioms RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29
U5_EXACT_SOURCE
printf '%s  %s\n' '6e72c8e66f2dbc2f12a65ac5c3b3b31d911df005d7de98d0d1f1e35445b7c2d8' 'U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' | sha256sum -c -
test ! -e "AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean"
cat > 'AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' <<'U5_EXACT_SOURCE'
import U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29
open RectangularH3 RectangularH3.Backwards107
open H3PureOriginalZeroDFourFrameAlternativeDec28
namespace RectangularH3.V24Central
example (a t u m:Nat)(p:(a,t,u,m)∈actualOldFreeD0Points)
 (hr:expected a (2*m) (L a (2*m)+t)=a*m+u):
 scopeFree48 a (2*m) (L a (2*m)+t):=
 every_old_free_D0_point_pays_original_scopeFree48_dec29 a t u m p hr
end RectangularH3.V24Central
#print axioms RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29
U5_EXACT_SOURCE
printf '%s  %s\n' '62f4129cc0710979482e61e0d033d811a8226580328cfc0b6d63fdf35ee34519' 'AuditU5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29.lean' | sha256sum -c -


# Distinct branches, no v133 accepted certificate group or old pure5 proof run.
u5_four_flow_data_440 || echo U5_R2_440_DATA_CHAIN_PARTIAL
if test -f U5ActualZeroBaselineFourFrameDataFromTheSameAcceptedOriginalPhaseArraysDec29.actual-K-accepted;then
 printf '%s  %s\n' 75cc3e31084695754de980adb1b125794da0b5ae5f3cabe3924413eb01769bcd PureAll771OldFreeD0PointReceiptsFromSameOriginalFourFrameNumericCheckDec29.olean | sha256sum -c -
 run_stage U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29 H3-FB-D0-Old771-Exact-Original-Free-Scope-Receipts-Strict-K-Dec29R2.tar.xz RectangularH3.V24Central.every_old_free_D0_point_pays_original_scopeFree48_dec29 || echo U5_R2_OLD771_SCOPE_UNACCEPTED
else echo SKIP_DEPENDENT_NO_ACTUAL_K U5EveryOldFreeD0OriginalPointPaysOriginalScopeFree48Dec29;fi
while IFS= read -r T; do
 if ! python3 - "$T" <<'DEPCHK'
import json,pathlib,sys
q=next(x for x in json.load(open('new-slice113-split-stage-plan.json'))['stages'] if x['module']==sys.argv[1])
for n in q['requires_prior_K']:assert pathlib.Path(n+'.actual-K-accepted').is_file(),n
DEPCHK
 then echo SKIP_DEPENDENT_NO_ACTUAL_K "$T";continue;fi
 mapfile -t targets < <(python3 - "$T" <<'TARGET_NAMES'
import json,sys
q=next(x for x in json.load(open('new-slice113-split-stage-plan.json'))['stages'] if x['module']==sys.argv[1])
print('\n'.join(q['named_axiom_outputs']))
TARGET_NAMES
 )
 run_stage "$T" "H3-FB-D0-Old113-Split-$T-Strict-Type-Independent-K-Dec29R2.tar.xz" "${targets[@]}" || echo U5_R2_113_SOURCE_STAGE_UNACCEPTED "$T"
done < <(python3 -c 'import json;print("\n".join(x["module"] for x in json.load(open("new-slice113-split-stage-plan.json"))["stages"]))')
accepted=$(find . -maxdepth 1 -name '*.actual-K-accepted' | wc -l)
printf 'U5_R2_ACTUAL_NEW_K %s 13; old v133 12 restore-only; no cut\n' "$accepted"
test "$accepted" = 13
)
 r2_rc=$?
 set -e
fi
printf 'COMBINED_R2_MATH_EXIT %s\n' "$r2_rc"
set +e
(
 set -euo pipefail
 trap - EXIT
 cd "$W/pure9"
 for log in fixed-pins.log lean.version runtime-check.log standard-check.log; do cp "$W/$log" "$log"; done
 printf 'phase=pure9 original_launcher_sha=%s; shared_exact_old12_no_replay\n' "7e0a3261260ca9662e6fe3b5ab03efdaa7936f3dce4fee5342c7fc479bd4c6a6" >> fixed-pins.log
 export H3_PINNED_FLEX_LITE_LEAN_PATH="$PWD:$(cat "$W/pure9-standard-path.txt")"
 export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
 if test "$r2_std_rc" = 0 && test "$r2_snapshot_rc" = 0; then
 python3 - <<'EXACT_STANDARD_SUBSET' | tee mathlib-raw-facet-check.log
from pathlib import Path as P
from hashlib import file_digest
import os,json
w=P(os.environ['W']);r=w/'complete-2601-proof-facets-pins.tsv';p=P('exact-2187-standard-proof-facets-pins.tsv')
assert file_digest(r.open('rb'),'sha256').hexdigest()=='29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c'
assert file_digest(p.open('rb'),'sha256').hexdigest()=='f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd'
a={};b={}
for f,d in [(r,a),(p,b)]:
 for row in f.read_text().splitlines():
  h,z,n=row.split('\t');assert n not in d;d[n]=(h,int(z))
assert len(a)==2601 and len(b)==2187 and all(a[n]==v for n,v in b.items())
paths=[P(x) for x in os.environ['LEAN_PATH'].split(':')]
identities=json.load(open(w/'shared-standard-2601-file-identities.json'));assert len(identities)==2601
amount=0
for n,(h,z) in b.items():
 q=next((d/n for d in paths if (d/n).is_file()),None)
 assert q and q.stat().st_size==z and q.resolve().is_relative_to(w/'mathlib'),n
 st=q.stat();assert identities[n]==[str(q.resolve()),st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns],n
 amount+=z
assert amount==484165952
print('EXACT_2187_SUBSET_OF_ACTUAL_2601_HASH_VERIFIED_STANDARD_FACETS_AND_SAME_FILE_IDENTITIES',amount,file_digest((w/'shared-standard-2601-file-identities.json').open('rb'),'sha256').hexdigest())
EXACT_STANDARD_SUBSET
 elif test -f "$W/pure9-preverified-standard-2187-file-identities.json"; then
 python3 - <<'CHECK_PURE9_ALREADY_HASHED' | tee mathlib-raw-facet-check.log
from pathlib import Path as P
from hashlib import file_digest
import os,json
w=P(os.environ['W']);f=P('exact-2187-standard-proof-facets-pins.tsv')
assert file_digest(f.open('rb'),'sha256').hexdigest()=='f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd'
a=json.load(open(w/'pure9-preverified-standard-2187-file-identities.json'));assert len(a)==2187
paths=[P(x) for x in os.environ['LEAN_PATH'].split(':')]
amount=0
for row in f.read_text().splitlines():
 h,z,n=row.split('\t');q=next((d/n for d in paths if (d/n).is_file()),None);assert q and q.stat().st_size==int(z),n
 st=q.stat();assert a[n]==[str(q.resolve()),st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns],n
 amount+=int(z)
assert amount==484165952
print('ACTUAL_2187_DIRECT_HASH_PREVERIFIED_AND_SAME_FILE_IDENTITIES',amount,file_digest((w/'pure9-preverified-standard-2187-file-identities.json').open('rb'),'sha256').hexdigest())
CHECK_PURE9_ALREADY_HASHED
 else
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('exact-2187-standard-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2187 and len({x.split('\t')[2]for x in rows})==2187
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==484165952
print('actual exact 2187 proof facets',total)
FCT

 fi
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD

run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo || return 1
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log exact-two-root-old-pure-parent-closure.json source-transport.json source-capsule-member-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
# No registered tag is a Grid proof here. Confirm prior exact raw,
# then execute only the nine previously unaccepted pure cover modules.
python3 - <<'PARENT_AUDIT'
from pathlib import Path as P
import json,hashlib
m=json.load(open('exact-two-root-old-pure-parent-closure.json'))
for n,v in m['modules'].items():
 p=P(n+'.olean');assert p.is_file() and len(p.read_bytes())==v['bytes'] and hashlib.sha256(p.read_bytes()).hexdigest()==v['sha256'],n
print('EXACT_12_RESTORE_ONLY_OLD_PARENT_SHA256_PASS')
PARENT_AUDIT
accepted=0
while IFS= read -r T; do
 if ! python3 - "$T" <<'DEPEND'
import sys,json,hashlib,pathlib
T=sys.argv[1];m=json.load(open('exact-two-root-old-pure-parent-closure.json'));q=next(v for v in json.load(open('nine-module-exact-new-stage-plan.json')) if v['module']==T)
for dep in q['requires_prior_K']:
 if dep in m['modules']:
  assert hashlib.sha256(pathlib.Path(dep+'.olean').read_bytes()).hexdigest()==m['modules'][dep]['sha256']
 else:
  assert pathlib.Path(dep+'.actual-K-accepted').is_file(),dep
DEPEND
 then echo SKIP_DEPENDENT_NO_ACTUAL_K "$T";continue;fi
 mapfile -t targets < <(python3 - "$T" <<'TARGET_NAMES'
import json,sys
q=next(v for v in json.load(open('nine-module-exact-new-stage-plan.json')) if v['module']==sys.argv[1])
print('\n'.join(q['named_axiom_outputs']))
TARGET_NAMES
 )
 if run_stage "$T" "H3-FB-D0-Pure-Cover-$T-Strict-Type-Independent-K-Dec29.tar.xz" "${targets[@]}";then accepted=$((accepted+1));else echo D0_PURE_NEW_STAGE_NOT_ACCEPTED "$T";fi
done < <(python3 -c 'import json; print("
".join(x["module"] for x in json.load(open("nine-module-exact-new-stage-plan.json"))))')
printf 'D0_PURE_EXACT_NATIVE7195_NINE_NEW_ACTUAL_K %s 9; geometry_and_all_7_actual_tags_still_required
' "$accepted"
test "$accepted" = 9
)
p9_rc=$?
set -e
printf 'COMBINED_R2_AND_PURE9_INDEPENDENT_PHASE_EXITS R2=%s pure9=%s; R3 retained separate; no cut\n' "$r2_rc" "$p9_rc"
test "$r2_rc" = 0 && test "$p9_rc" = 0
