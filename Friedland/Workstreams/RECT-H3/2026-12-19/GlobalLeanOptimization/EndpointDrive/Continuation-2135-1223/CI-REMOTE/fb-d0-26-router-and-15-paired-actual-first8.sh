#!/usr/bin/env bash
# Actual native original route / weighted paired head. Selected 34 exact prior raw only.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = 'fb-d0-26-router-and-15-paired-actual-first8'
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
DATA_COMMIT=80b25efc174c1dd190fbfffe722e6e26db227f3b
[[ "$DATA_COMMIT" =~ ^[0-9a-f]{40}$ ]]
export DATA_COMMIT
DROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
export DROOT
W=$(mktemp -d "$RUNNER_TEMP/h3-native-fb-d0-route-pair.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
cd "$W"
awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
printf 'capsule=%s commit=%s path=%s script_sha=%s data_commit=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$DATA_COMMIT" | tee fixed-pins.log
cat > transport.json <<'META_EOF'
{
  "archive": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz",
  "archive_sha256": "34e8206964a6bc3fefdfb8c66ea52db3236c877cd5b2ff00b6ebcd5686545840",
  "archive_bytes": 2255232,
  "parts": [
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part00.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "d5be84fdc2e57a4c207a86fa3742a172170b787a0270623c31ac71fab94f8ceb",
      "raw_bytes": 500000,
      "raw_sha256": "72fda0e0ea4899be1550019278f288591ffb81169d6f4f6de6cdb76287f0c7cc"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part01.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "d4d49c47c48c09b1a30f18ac741a2eebd1f4694ee5dc8e6b87bb8e0be52ec54f",
      "raw_bytes": 500000,
      "raw_sha256": "3f4bc931c1f52190f2b70689481f8b91face3faae9e85cda3364908cbe53cf8d"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part02.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "685d90819d81790c70b7374195c689d3aabda90dd1386d40823b5f0d22fcc5ea",
      "raw_bytes": 500000,
      "raw_sha256": "c5e1d386b912ab2cdabcd23387e28adb4c84a71ef1fa2d1cc522e84dc2f77d47"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part03.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "6adbfd23cffc817bee361fe05f4f9deb27b32bbf23d1e92fd81ba6c051c553ed",
      "raw_bytes": 500000,
      "raw_sha256": "c20fb4bc33d3783ae6d64c1fd58334de4c25dd6b3b33bf2b6c5f36919a498ac8"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part04.b64.txt",
      "text_bytes": 340313,
      "text_sha256": "05b79accd0726d1d5e897ade46096d22cf54d4a8890af79d06d6dcde526e76de",
      "raw_bytes": 255232,
      "raw_sha256": "cf5ddb16256dbf9592767bd9b5cc819236d301e5fd9d96179710ca2ecf67a700"
    }
  ],
  "status": "SOURCE-ONLY no new accepted Lean"
}
META_EOF
python3 - <<'PY' | tee exact-old-data-transport.log
import os,hashlib,pathlib,base64,json,subprocess,tarfile
m=json.load(open('transport.json')); pieces=[]
for x in m['parts']:
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+os.environ['DATA_COMMIT']+'/'+os.environ['DROOT']+'/'+x['name']
 p=pathlib.Path(x['name'])
 subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
 b=p.read_bytes();assert len(b)==x['text_bytes'] and hashlib.sha256(b).hexdigest()==x['text_sha256'],x['name']
 d=base64.b64decode(b.strip(),validate=True);assert len(d)==x['raw_bytes'] and hashlib.sha256(d).hexdigest()==x['raw_sha256']; pieces.append(d)
 print('exact immutable data part',x['name'],x['text_bytes'],x['text_sha256'])
raw=b''.join(pieces);assert len(raw)==m['archive_bytes'] and hashlib.sha256(raw).hexdigest()==m['archive_sha256']
p=pathlib.Path(m['archive']);p.write_bytes(raw)
dest=pathlib.Path('input');dest.mkdir()
with tarfile.open(p) as z:
 for x in z:
  q=pathlib.PurePosixPath(x.name);assert not q.is_absolute() and '..' not in q.parts and (x.isfile() or x.isdir()),q
 z.extractall(dest,filter='data')
print('exact archive',p.name,len(raw),m['archive_sha256'])
PY
(cd input; sha256sum -c SHA256SUMS)
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee lean.version
grep -F "version $LVER," lean.version
(cd "$W/lean-$LVER-linux/lib/lean"; printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -) | tee standard-runtime-check.log
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
test "$(git -C mathlib rev-parse HEAD^{tree})" = f18edc0401eb2459e5241329743eb8626fdff148
mapfile -t front < <(python3 -c 'import json; print("\n".join(x for x in json.load(open("input/actual-verified-original-router-physical-closure.json"))["actual_standard_roots"] if x.startswith("Mathlib.")))')
(cd mathlib
 printf '%s\n' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain' | sha256sum -c -
 timeout 360 lake exe cache get "${front[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH); test -n "$LP"
export LEAN_PATH="$W/input/new-source:$W/input/parents:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_KERNEL_PATH="$LEAN_PATH"
export W
python3 - <<'PY' | tee exact-standard-router-facet-check.log
import os,pathlib,hashlib,json
w=pathlib.Path(os.environ['W']);inp=w/'input'
m=json.load(open(inp/'actual-verified-original-router-physical-closure.json'))
assert len(m['raw'])==34 and len(m['actual_header_imports'])==34
for x in m['raw']:
 p=inp/'parents'/(x['module']+'.olean')
 assert p.stat().st_size==x['raw_bytes'] and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==x['raw_sha256'],x['module']
 print('actual exact original parent',x['module'],x['raw_sha256'])
lines=(inp/'exact-standard-router-proof-facets.tsv').read_text().splitlines();assert len(lines)==6210 and len({x.split('\t')[2] for x in lines})==6210
paths=[pathlib.Path(x) for x in os.environ['LEAN_PATH'].split(':')]
for line in lines:
 h,n,rel=line.split('\t');p=next((q/rel for q in paths if (q/rel).is_file()),None)
 assert p and p.stat().st_size==int(n) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,rel
print('actual exact original standard proof facets',len(lines))
PY
# Each target has independent acceptance. No dependent target sees a failed output.
python3 - <<'PY'
import os,pathlib,hashlib,json,re,subprocess,tarfile,base64,sys
w=pathlib.Path(os.environ['W']);inp=w/'input';src=inp/'new-source'
def H(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def run(phase,mod,cmd,timeout=180):
 log=src/(mod+'.'+phase+'.log'); metrics=src/(mod+'.'+phase+'.metrics')
 with log.open('wb') as f:
  p=subprocess.run(['/usr/bin/time','-f',phase+'_s=%e peak_rss_kib=%M exit=%x','-o',str(metrics),'timeout',str(timeout),*cmd],cwd=src,stdout=f,stderr=subprocess.STDOUT)
 if p.returncode:
  print('ACTUAL_STAGE_'+phase.upper()+'_FAILED',mod,p.returncode,flush=True)
  print('\n'.join(log.read_text(errors='replace').splitlines()[-60:]),flush=True)
  return False
 text=log.read_text(errors='replace')
 if re.search(r'(^|\s)(error:|warning:|PANIC|sorryAx)',text,re.M):
  print('ACTUAL_STAGE_OUTPUT_DIAGNOSTIC',mod,phase,text[-5000:],flush=True);return False
 return True
def emit(p):
 n=p.stat().st_size;h=H(p)
 if n<=1048576:
  print('H3_ARTIFACT_BEGIN',p.name,n,h,flush=True)
  b=base64.b64encode(p.read_bytes()).decode()
  for i in range(0,len(b),3000):print('H3_ARTIFACT_CHUNK '+b[i:i+3000])
  print('H3_ARTIFACT_END',h,flush=True)
 else:
  d=p.read_bytes();parts=[]
  for i in range(0,len(d),600000):
   q=p.with_name(p.name+f'.part{i//600000:03d}');q.write_bytes(d[i:i+600000]);parts.append(q)
  print('H3_ARTIFACT_AGGREGATE_BEGIN',p.name,n,h,len(parts),flush=True)
  for q in parts:emit(q)
  print('H3_ARTIFACT_AGGREGATE_END',p.name,n,h,len(parts),flush=True)
plan=json.load(open(inp/'new-stage-plan.json')); accepted=set()
for x in plan:
 mod=x['module']; a=src/('Audit'+mod+'.lean');p=src/(mod+'.lean');o=src/(mod+'.olean')
 assert H(p)==x['source_sha256'] and H(a)==x['audit_sha256']
 if not set(x['requires_prior_new_K'])<=accepted:print('SKIP_DEPENDENT_NO_ACTUAL_K',mod,flush=True);continue
 flags=['lean','-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 if not run('strict',mod,flags+['-o',o.name,p.name]):continue
 if not run('type-axioms',mod,flags+[a.name]):o.unlink(missing_ok=True);continue
 s=(src/(mod+'.type-axioms.log')).read_text();expected=set(x['expected_named_axiom_outputs'])
 named=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
 if len(named)!=len(expected) or {n for n,_ in named}!=expected or any(set(v.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'} for _,v in named):
  print('ACTUAL_STAGE_TYPE_AXIOM_MISMATCH',mod,named,sorted(expected),flush=True);o.unlink(missing_ok=True);continue
 (src/(mod+'.type-axioms.json')).write_text(json.dumps({'verified_named_std3':named},indent=2)+'\n')
 if not run('kernel',mod,['leanchecker','-v',mod]):o.unlink(missing_ok=True);continue
 if 'replaying '+mod not in (src/(mod+'.kernel.log')).read_text():print('ACTUAL_KERNEL_REPLAY_MARKER_MISSING',mod,flush=True);o.unlink(missing_ok=True);continue
 accepted.add(mod)
 receipt=src/(mod+'.acceptance.log');receipt.write_text(f'FB_D0_ACTUAL_STRICT_EXACT_TYPES_STD3_INDEPENDENT_KERNEL_ACCEPTED module={mod} exact_types={len(expected)} raw_sha256={H(o)} no_whole_scope_claim\n')
 print(receipt.read_text().strip(),flush=True)
 for phase in ['strict','type-axioms','kernel']:print((src/(mod+'.'+phase+'.metrics')).read_text().strip(),flush=True)
 include=[p,a,o,*[src/(mod+'.'+phase+'.'+suf) for phase in ['strict','type-axioms','kernel'] for suf in ['log','metrics']],src/(mod+'.type-axioms.json'),receipt,inp/'actual-verified-original-router-physical-closure.json',inp/'exact-standard-router-facet-provenance.json',inp/'new-stage-plan.json',w/'fixed-pins.log',w/'exact-old-data-transport.log',w/'runtime-check.log',w/'standard-runtime-check.log',w/'exact-standard-router-facet-check.log',w/'lean.version']
 sums=w/(mod+'.SHA256SUMS');assert len({p.name for p in include})==len(include)
 sums.write_text(''.join(H(p)+'  '+p.name+'\n' for p in include))
 archive=w/('H3-CI-FB-D0-Original-Route-Pair-'+mod+'-Strict-Type-Independent-K-Dec29.tar.xz')
 with tarfile.open(archive,'w:xz') as z:
  for p in include+[sums]:z.add(p,arcname=p.name,recursive=False)
 emit(archive)
print('ACTUAL_NEW_FB_D0_ROUTE_PAIR_K_TOTAL',len(accepted),len(plan),flush=True)
if len(accepted)!=len(plan):sys.exit(1)
PY
