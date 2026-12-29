#!/usr/bin/env bash
# R4R1 actual17/21; pure9 ALL and old113 ALL accepted. Only 4 original scope sources pending.
# All old accepted raw with exact hash, load-only. No pure5 rerun, no additional numerical search.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fb-d0-four-frame-five-defeq-r9'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-current-narrow-phase.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
export W LVER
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

cat > R5-source-transport.json <<'R5_DATA'
{
  "archive": "H3-FB-D0-R9-OnlyThree-Five-Observed-Exact-Owner-Phase-Defeq-Rewrites-SOURCE-ONLY-Dec29.tar.xz",
  "bytes": 39156,
  "sha256": "944965833894841ca85a381e12879668f43a1f1b66cbc5fad32fab93c6cad555",
  "text_name": "H3-FB-D0-R9-OnlyThree-Five-Observed-Exact-Owner-Phase-Defeq-Rewrites-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
  "text_bytes": 52209,
  "text_sha256": "beb9bd0043d2eabc83ef894bab049ed4bad944bba2b694391f5f173b4f849b23",
  "text_blob": "42f24f187b79a05a8aec12a8e289931b3689fa31"
}
R5_DATA
python3 - <<'SOURCE_VERIFY_R5' | tee R5-source-capsule-member-check.log
from pathlib import Path as P
import hashlib,base64,io,tarfile,json,os,subprocess,re
H=lambda b:hashlib.sha256(b).hexdigest()
m=json.load(open('R5-source-transport.json'));c=os.environ['CAPSULE_COMMIT'];assert re.fullmatch(r'[0-9a-f]{40}',c)
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
p=P(m['text_name']);subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90','https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+prefix+m['text_name'],'-o',str(p)],check=True)
t=p.read_bytes();assert H(t)==m['text_sha256'] and len(t)==m['text_bytes'];assert hashlib.sha1(f'blob {len(t)}\0'.encode()+t).hexdigest()==m['text_blob']
b=base64.b64decode(t.strip(),validate=True);assert H(b)==m['sha256'] and len(b)==m['bytes']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 for f in z:
  assert f.isfile() and len(P(f.name).parts)==1 and not P(f.name).is_absolute() and '..' not in P(f.name).parts and not P(f.name).exists();P(f.name).write_bytes(z.extractfile(f).read())
subprocess.run(['sha256sum','-c','SHA256SUMS'],check=True)
a=json.load(open('R9-three-exact-stage-plan.json'));assert len(a)==3 and all(H(P(x['module']+'.lean').read_bytes())==x['source_sha256']and H(P('Audit'+x['module']+'.lean').read_bytes())==x['audit_sha256'] for x in a)
prior=json.load(open('R6-actual-first-restoration-pin.json'));assert prior['module'] not in {x['module'] for x in a} and H(P(prior['module']+'.lean').read_bytes())==prior['source_sha256'] and H(P('Audit'+prior['module']+'.lean').read_bytes())==prior['audit_sha256']
r=json.load(open('R4R1-actual17-Git-custody.json'));assert r['actual_total']==17 and r['git_immutable_archive_readback']==17 and not set(x['module']for x in a)&set(x['module']for x in r['receipts'])
assert len(json.load(open('R2-old-original-and-v133-accepted-raw-pins.json')))==43
print('R9_EXACT_ONLY_THREE_NEW_ACTUAL18_RESTORE_ONLY',m['sha256'])
SOURCE_VERIFY_R5
cp R2-old-original-and-v133-accepted-raw-pins.json exact-flex-core-parent-and-donor-pins.json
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
   else:
    dst=pathlib.Path(n);assert not dst.exists(),('duplicate prior raw',n);dst.write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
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
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
p=pathlib.Path('complete-2601-proof-facets-pins.tsv');assert hashlib.file_digest(p.open('rb'),'sha256').hexdigest()=='29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c'
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');assert n.split('/')[0]!='Cli' and not n.split('/')[0].startswith('Cli.olean'),('Cli required',n);p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
FCT

python3 - <<'R5_EXACT_REQUIRED_PATHS' | tee R5-actual-required-paths.log
from pathlib import Path as P
import os
w=P(os.environ['W']).resolve();math=(w/'mathlib').resolve();rt=(w/('lean-'+os.environ['LVER']+'-linux')).resolve();opt=(math/'.lake/packages/Cli/.lake/build/lib/lean').resolve()
parts=os.environ['LP'].split(':');assert parts and all(parts)
paths=[];missing=[]
for x in parts:
 p=P(x);assert p.is_absolute();q=p.resolve();assert q.is_relative_to(math) or q.is_relative_to(rt)
 if q.is_dir():
  if q not in paths:paths.append(q)
 else:assert q==opt and not q.exists();missing.append(q)
rtlib=(rt/'lib/lean').resolve();assert rtlib.is_dir()
if rtlib not in paths:paths.append(rtlib)
print('R5_ONLY_EXACT_OPTIONAL_CLI_OMISSION_AFTER_2601_SHA_NO_CLI',len(missing),flush=True)
(w/'R5-standard-path.txt').write_text(':'.join(map(str,paths))+'\n')
R5_EXACT_REQUIRED_PATHS
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$(cat R5-standard-path.txt)"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
# The only newly accepted previous selector is restore-only; no --run selector or six old raw providers.
 python3 - <<'RESTORE_ACTUAL_SELECTOR' | tee R4-accepted-selector-restore-only.log
from pathlib import Path as P
from hashlib import sha256
import base64,json,tarfile,io,subprocess,re
H=lambda b:sha256(b).hexdigest()
p=P('prior-actual-440-selector.b64.txt')
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/bf3db25e83d06f352dd061b106db1e7ab7d59cb3/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162271224504-H3-FB-D0-U5-Actual-Original-440-Selected-Scalar-Data-11-Exact-Raw-Types-Bodies-Independent-K-Dec29.tar.xz.b64.txt'
subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
t=p.read_bytes();assert len(t)==189244 and H(t)=='67eca881b02b6773240e7b00092632befe8286a3cff7b37e186c2fa64d7f3e70'
b=base64.b64decode(t.strip(),validate=True);assert len(b)==141932 and H(b)=='33816b21f4df7cc4f32e650f662db29f77d541fdc218b17bb90a66fbca7b8ef8'
n='U5ExactOriginalFourFlowAndFreeDataSelectedDec29'
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 ns=z.getmembers();assert all(x.isfile() and P(x.name).name==x.name for x in ns)
 f={x.name:z.extractfile(x).read()for x in ns};rows=[x.split('  ',1)for x in f['SHA256SUMS'].decode().splitlines()];assert len(rows)==15 and len(f)==16 and set(k for h,k in rows)==set(f)-{'SHA256SUMS'} and all(H(f[k])==h for h,k in rows)
 raw=f[n+'.olean'];assert H(raw)=='0ddb6216a8f495bdb956b8f9ae8ff416722d2b730ed5a306ad6d1b58ecdfc8a3'
 want=f['requested-exact-original-numeric-declarations.txt'].decode().splitlines();assert len(want)==11
 typ=json.loads(f[n+'.type-axioms.json'])['verified_named_std3'];assert len(typ)==11 and {a for a,_ in typ}==set(want)
 assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in typ)
 assert set(re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',f[n+'.selector.log'].decode(),re.M))==set(want)
 assert 'replaying '+n in f[n+'.kernel.log'].decode()
 for phase in ['selector','type','kernel']:assert re.search(r'\bexit=0\b',f[n+'.'+phase+'.metrics'].decode())
 assert 'U5 ORIGINAL 11 EXACT RAW TYPES/BODIES DO_CHECK STD3 INDEPENDENT_K' in f[n+'.acceptance.log'].decode()
 dest=P(n+'.olean');assert not dest.exists();dest.write_bytes(raw)
 print('ACTUAL_440_SELECTOR_ORIGINAL11_PRIOR_K_RESTORE_ONLY',H(raw),flush=True)
P(n+'.prior-actual-K-loaded').touch()
RESTORE_ACTUAL_SELECTOR

python3 - <<'RESTORE_R6_ACTUAL_FIRST' | tee R6-first-actual-K-restore-only.log
from pathlib import Path as P
import hashlib,json,base64,io,tarfile,subprocess,os,re
H=lambda b:hashlib.sha256(b).hexdigest()
m=json.load(open('R6-actual-first-restoration-pin.json'))
c=os.environ['CAPSULE_COMMIT'];assert re.fullmatch(r'[0-9a-f]{40}',c)
n=m['module'];assert n=='U5ActualZeroBaselineOriginalFourFlowAndFreeFrameDataOnlyDec29'
p=P('prior-R6-actual-first.b64.txt')
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+prefix+m['text_name']
subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
t=p.read_bytes();assert len(t)==m['text_bytes'] and H(t)==m['text_sha256'] and hashlib.sha1(f'blob {len(t)}\0'.encode()+t).hexdigest()==m['text_blob']
b=base64.b64decode(t,validate=True);assert len(b)==m['archive_bytes'] and H(b)==m['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 ns=z.getmembers();assert all(x.isfile() and P(x.name).name==x.name for x in ns)
 f={x.name:z.extractfile(x).read() for x in ns}
 rows=[x.split('  ',1) for x in f[n+'.SHA256SUMS'].decode().splitlines()]
 assert len(rows)==m['inner_members']==32 and len(f)==33 and set(k for h,k in rows)==set(f)-{n+'.SHA256SUMS'} and all(H(f[k])==h for h,k in rows)
 assert H(f[n+'.lean'])==m['source_sha256'] and H(f['Audit'+n+'.lean'])==m['audit_sha256']
 assert f[n+'.lean']==P(n+'.lean').read_bytes() and f['Audit'+n+'.lean']==P('Audit'+n+'.lean').read_bytes()
 assert H(f[n+'.olean'])==m['raw_sha256']=='2541def62154ae7a7cac97ee0c3b199595bb159e74973ca524ccd409dbc68294'
 types=json.loads(f[n+'.type-axioms.json'])['verified_named_std3']
 assert len(types)==2 and {name for name,_ in types}==set(m['named_axiom_outputs'])
 assert all(not(set(ax.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}) for _,ax in types)
 for phase in ['strict','type','kernel']:
  assert re.search(r'\bexit=0\b',f[n+'.'+phase+'.metrics'].decode())
 assert 'replaying '+n in f[n+'.kernel.log'].decode()
 assert f[n+'.acceptance.log'].decode().strip()=='FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module='+n+'; exact_named_types=2; std3; independent_K; no_cut'
 dest=P(n+'.olean');assert not dest.exists();dest.write_bytes(f[n+'.olean'])
 print('ACTUAL_R6_FIRST_EXACT_ORIGINAL_K_RESTORE_ONLY',n,H(dest.read_bytes()),flush=True)
P(n+'.prior-actual-K-loaded').touch()
RESTORE_R6_ACTUAL_FIRST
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
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then cat "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then cat "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then cat "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log R5-source-transport.json R5-source-capsule-member-check.log exact-missing-standard-source-SHA256SUMS exact-missing-standard-12-facets.tsv R5-observed-namespace-only-provenance.json R6-four-exact-stage-plan.json R6-PRICE-EXACT-LOCAL-LET-ATOM-ALIGNMENT-PROVENANCE.json ACTUAL-R5-LOWERCASE-JOB162295176596-TERMINAL-FAILED.log ACTUAL-THIRD-DEGREE-ORIGINAL-DEFINITION-METADATA.log ACTUAL-PURE-PRICE-OMEGA-SHAPE-STRICT.log ACTUAL-PURE-PRICE-OMEGA-SHAPE-STRICT.metrics.json R5-original-two-theorem-provider-actual-raw-metadata.log R5-actual-required-paths.log R4-accepted-selector-restore-only.log R9-three-exact-stage-plan.json R7-observed-only-unused-simp-args-provenance.json R6-actual-first-restoration-pin.json R6-first-actual-K-restore-only.log R7-three-exact-stage-plan.json R8-OBSERVED-OUTER-BEFORE-INNER-PROVENANCE.json ACTUAL-R7-JOB162315373067-TERMINAL-EXACT.log ACTUAL-PURE-OUTER-REWRITE-FIXTURE.log ACTUAL-PURE-OUTER-REWRITE-FIXTURE.metrics.json R8-three-exact-stage-plan.json R9-EXACT-FIVE-OBSERVED-OWNER-PHASE-REPAIRS-PROVENANCE.json ACTUAL-R8-JOB162322675123-FULL-TERMINAL-EXACT.log ACTUAL-PURE-FIVE-OBSERVED-OWNER-FIXTURE.log ACTUAL-PURE-FIVE-OBSERVED-OWNER-FIXTURE.metrics.json ACTUAL-PRIOR-PURE-ORIGINAL-PHASE-DEFINITIONS.lean.txt)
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

# Exactly three new attempts; R6 first restored; independent last branches after common second K.
while IFS= read -r T;do
 if ! python3 - "$T" <<'R5_DEPEND'
import pathlib,json,sys
q=next(x for x in json.load(open('R9-three-exact-stage-plan.json'))if x['module']==sys.argv[1])
for n in q['requires_prior_K']:
 mark='.prior-actual-K-loaded' if n=='U5ActualZeroBaselineOriginalFourFlowAndFreeFrameDataOnlyDec29' else '.actual-K-accepted'
 assert pathlib.Path(n+mark).is_file(),n
assert pathlib.Path('U5ExactOriginalFourFlowAndFreeDataSelectedDec29.prior-actual-K-loaded').is_file()
R5_DEPEND
 then echo SKIP_DEPENDENT_NO_ACTUAL_K "$T";continue;fi
 mapfile -t targets < <(python3 - "$T" <<'R5_NAMES'
import json,sys
q=next(x for x in json.load(open('R9-three-exact-stage-plan.json'))if x['module']==sys.argv[1]);print('\n'.join(q['named_axiom_outputs']))
R5_NAMES
 )
 run_stage "$T" "H3-FB-D0-OnlyThreeR9-$T-Strict-Type-Independent-K-Dec29.tar.xz" "${targets[@]}" || echo R9_NEW_STAGE_UNACCEPTED "$T"
done < <(python3 -c 'import json; print("\n".join(x["module"]for x in json.load(open("R9-three-exact-stage-plan.json"))))')
accepted=$(find . -maxdepth 1 -name '*.actual-K-accepted'|wc -l)
printf 'R9_ONLY3_NEW_ACTUAL_K %s 3; prior actual18 old113+pure9 and R6first, old12, oldselector restore-only; no cut\n' "$accepted"
test "$accepted" = 3
