#!/usr/bin/env bash
# One original FB half-width/D0 source correction, no old physical or other20 math.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN LEAN_PATH LEAN_KERNEL_PATH
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = fb-d0-original-volume-r4-one-only
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
DROOT=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
W=$(mktemp -d "$RUNNER_TEMP/h3-fb-half-width-original-volume-R4-one.XXXXXXXX")
cd "$W";trap 'rm -rf -- "$W"' EXIT
export W LEAN_NUM_THREADS=1
awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W"|awk 'NR==2{exit($4<6000000)}'
printf 'capsule=%s commit=%s path=%s script_sha=%s exact_one_K_module_no_other_R3_replay\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA"|tee fixed-pins.log
src=H3-FB-True-HalfWidth-D0-Original-R3-Only-807-Exact-Standard-Module-Source-Only-Dec29.tar.xz
curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/f3070b9668b4f72689d6a8ece74f13b76ea08699/$DROOT/$src.b64.txt" -o source.b64
test "$(wc -c < source.b64)" = 159008
printf '%s  source.b64\n' 601cd0c3aac75e9092cd482d80c3376e3e648e18285a1e1c933618df35e6bf73|sha256sum -c -
base64 -d source.b64 > source.tar.xz
test "$(wc -c < source.tar.xz)" = 119256
printf '%s  source.tar.xz\n' b2e96f247abd0a6f9d51b6fa92f1487d3e62a09060aa12d4c68fe4deed556634|sha256sum -c -
mkdir input
python3 - <<'PY'
from pathlib import Path as P
import hashlib,tarfile
d=P('input');H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open('source.tar.xz')as t:
 rows={n:h for h,n in(l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines())};assert len(rows)==8 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 for n,h in rows.items():
  assert P(n).name==n and t.getmember(n).isfile();v=t.extractfile(n).read();assert H(v)==h;(d/n).write_bytes(v)
 (d/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
print('exact original R3 source one only and minimal standard metadata 8/8')
PY
(cd input;sha256sum -c SHA256SUMS)
# Apply only the actually observed oddPay normalization line; all original R3
# header/facet metadata and exact public audit remain byte identical.
ov="H3-FB-Original-HalfWidth-D0-Volume-R4-Only-Observed-OddPay-Cast-Source-Overlay-Dec29.tar.xz"
curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/$DROOT/$ov.b64.txt" -o overlay.b64
test "$(wc -c < overlay.b64)" = 9616
printf '%s  overlay.b64\n' 77dac25dbdca714fd80ea2773215ebe1237693a3a584e80cae1698a3d0817a70|sha256sum -c -
base64 -d overlay.b64 > overlay.tar.xz
test "$(wc -c < overlay.tar.xz)" = 7212
printf '%s  overlay.tar.xz\n' 6213090df975cb23f862a7fa9431c7bfd2be5d4d1c7fc29e08d3f315bbc00a3d|sha256sum -c -
python3 - <<'PY'
from pathlib import Path as P
import hashlib,tarfile,json
H=lambda b:hashlib.sha256(b).hexdigest();d=P('input')
with tarfile.open('overlay.tar.xz')as t:
 rows={n:h for h,n in(l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines())};assert len(rows)==5 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 files={}
 for n,h in rows.items():
  assert P(n).name==n and t.getmember(n).isfile();v=t.extractfile(n).read();assert H(v)==h;files[n]=v
 r=json.loads(files['EXACT-R4-ODDPAY-ACTUAL-OBSERVED-CAST-CORRECTION-RECEIPT.json']);assert r['R3_actual_accepted_new_modules']==0 and r['R3_actual_strict_exit']==1 and r['R3_first_actual_failure_line']==52
 m='OriginalFiniteTopActualVolumeForcesPositiveThirdDegreeExceptEvenFiveSixSevenSeamsDec28';name=m+'.lean'
 old=(d/name).read_bytes();assert H(old)==r['R3_volume_old_source_sha256']=='a57106fce6035acb51c9c0bd374d2e573c88312fb5951b0d1b56d2a7e9cb594f'
 before=b'   apply old (n+1)\n   nlinarith only [id,ma,positive]'
 after=b'   apply old (n+1)\n   rw [Nat.cast_add,Nat.cast_one]\n   nlinarith only [id,ma,positive]'
 assert old.count(before)==1 and old.replace(before,after)==files[name] and H(files[name])==r['R4_volume_new_source_sha256']=='c155ec4d514327d6ec44a5ae14bbd2a9cfe77d23dc7a4595679be77cdd04a6a2'
 assert H((d/('Audit'+m+'.lean')).read_bytes())==r['original_unchanged_audit_sha256']=='5eac3e743b571fbce92a0e7413cb89e58f015212a4149d62c95e48ee15a28296'
 oldp=json.loads((d/'exact-single-volume-stage-plan.json').read_bytes());newp=json.loads(files['exact-single-volume-stage-plan.json']);assert all(newp[k]==oldp[k] for k in oldp if k not in ('source_sha256','status'))
 assert H(files['ACTUAL-R3-FAILED-JOB162352047030.log'])==r['R3_exact_log_sha256']
 for n,v in files.items():(d/n).write_bytes(v)
 print('R4 observed oddPay one-line cast repair only; exact R3 metadata/source original before overlay; no other proof')
PY
LVER=4.33.1;ML=0df444a360eaa60ab8c11dca51a86af692955474;LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG"|sha256sum -c -|tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
lean --version|tee lean.version
grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' lean.version
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
test "$(git -C mathlib rev-parse HEAD^{tree})" = f18edc0401eb2459e5241329743eb8626fdff148
(cd mathlib;printf '%s\n' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain'|sha256sum -c -
 timeout 360 lake exe cache get Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain)
LP=$(cd mathlib && env -u LEAN_PATH -u LEAN_KERNEL_PATH lake env printenv LEAN_PATH);test -n "$LP"
export LP
LP=$(python3 - <<'PY'
from pathlib import Path as P
import os,json
w=P(os.environ['W']);a=os.environ['LP'].split(':');runtime=w/'lean-4.33.1-linux/lib/lean';optional=w/'mathlib/.lake/packages/Cli/.lake/build/lib/lean'
h=json.load(open(w/'input/exact-minimal-volume-807-module-header-closure.json'))
assert a and a[-1]==str(runtime) and all(x and P(x).is_absolute()for x in a)
assert not any(n=='Cli'or n.startswith('Cli.')for n in h['headers'])
k=[];om=[]
for x in a:
 p=P(x)
 if p.is_dir():k.append(x)
 else:assert p==optional and not p.exists()and not p.is_symlink()and optional.parents[3].is_dir(),('mandatory path absent',x);om.append(x)
assert len(om)<=1
(w/'actual-standard-path-normalization.json').write_text(json.dumps({'kept_exact_existing':k,'omitted_only_optional_Cli':om,'runtime_archive_verified':True},indent=2)+'\n')
print(':'.join(k))
PY
)
export LEAN_PATH="$W/input:$LP" LEAN_KERNEL_PATH="$W/input:$LP"
python3 - <<'PY'|tee exact-807-standard-original-header-and-facet-check.log
from pathlib import Path as P
import os,sys,json,hashlib
w=P(os.environ['W']);d=w/'input';sys.path.insert(0,str(d));from olean_header import imports
h=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
g=json.load(open(d/'exact-minimal-volume-807-module-header-closure.json'));tab=d/'exact-minimal-volume-807-modules-2421-proof-facets.tsv'
assert h(tab)==g['exact_minimal_standard_proof_facets_sha256']=='672f603c38ad1c9657fe04355a8f4e2f80602f031b61e64525825160fd49c3dd'
assert len(g['headers'])==807 and len(g['exact_runtime_direct_boundary'])==180 and g['roots']==['Mathlib.Tactic.Linarith','Mathlib.Tactic.Ring']
paths=[P(x)for x in os.environ['LEAN_PATH'].split(':')]
rows=tab.read_text().splitlines();assert len(rows)==2421 and len({l.split('\t')[2]for l in rows})==2421
actual=0
for l in rows:
 x,z,r=l.split('\t');p=next((p/r for p in paths if(p/r).is_file()),None);assert p and p.stat().st_size==int(z)and h(p)==x,('fixed proof facet mismatch',r)
 actual+=int(z)
 if r.endswith('.olean'):
  n=r.removesuffix('.olean').replace('/','.')
  assert n in g['headers']and imports(p.read_bytes())==g['headers'][n],('actual standard header mismatch',n)
assert actual==534582176
runtime=w/'lean-4.33.1-linux/lib/lean'
for n in g['exact_runtime_direct_boundary']:
 r=n.replace('.','/')+'.olean';p=next((p/r for p in paths if(p/r).is_file()),None)
 assert p and p.resolve()==(runtime/r).resolve()and p.is_file(),('fixed runtime core boundary invalid',n)
print('ACTUAL_EXACT_ORIGINAL_VOLUME_STANDARD',807,2421,actual,'runtime boundaries180 actual header match; no H3 research parents')
PY
python3 - <<'PY'
from pathlib import Path as P
import hashlib,re,json,subprocess,tarfile,base64,os,sys
W=P(os.environ['W']);D=W/'input';x=json.load(open(D/'exact-single-volume-stage-plan.json'))
H=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
m=x['module'];p=D/(m+'.lean');a=D/('Audit'+m+'.lean');o=D/(m+'.olean')
assert H(p)==x['source_sha256']=='c155ec4d514327d6ec44a5ae14bbd2a9cfe77d23dc7a4595679be77cdd04a6a2' and H(a)==x['audit_sha256']=='5eac3e743b571fbce92a0e7413cb89e58f015212a4149d62c95e48ee15a28296' and not x['requires_prior_new_K']
assert not o.exists()
def run(phase,cmd,to=180):
 l=D/(m+'.'+phase+'.log');z=D/(m+'.'+phase+'.metrics')
 with l.open('wb')as f:r=subprocess.run(['/usr/bin/time','-f',phase+'_s=%e peak_rss_kib=%M exit=%x','-o',str(z),'timeout',str(to),*cmd],cwd=D,stdout=f,stderr=subprocess.STDOUT)
 print(z.read_text().strip(),flush=True)
 s=l.read_text(errors='replace')
 if r.returncode or re.search(r'(^|\s)(error:|warning:|PANIC|sorryAx|Lean\.ofReduceBool)',s,re.M):
  print('ACTUAL_STAGE_'+phase.upper()+'_FAILED',m,r.returncode,flush=True);print(s[:12000]);sys.exit(1)
 return s
fl=['lean','-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
run('strict',fl+['-o',o.name,p.name],x['strict_timeout_s'])
s=run('type-axioms',fl+[a.name]);names=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M);assert len(names)==4 and {n for n,_ in names}==set(x['expected_named_axiom_outputs'])
assert all(set(z.replace(',',' ').split())<={'propext','Classical.choice','Quot.sound'}for _,z in names)
aj=D/(m+'.type-axioms.json');aj.write_text(json.dumps({'verified_named_std3':names},indent=2)+'\n')
k=run('kernel',['leanchecker','-v',m]);assert 'replaying '+m in k.splitlines()and o.is_file()
r=D/(m+'.acceptance.log');r.write_text(f'FB_D0_ACTUAL_STRICT_EXACT_TYPES_STD3_INDEPENDENT_KERNEL_ACCEPTED module={m} exact_types={len(names)} raw_sha256={H(o)} no_whole_scope_claim; isolated_R4_first_only_observed_odd_cast_repair\n')
print(r.read_text().strip(),flush=True)
files=[p,a,o,aj,r,*[D/(m+'.'+phase+'.'+s)for phase in ['strict','type-axioms','kernel']for s in ['log','metrics']],D/'exact-single-volume-stage-plan.json',D/'exact-minimal-volume-807-module-header-closure.json',D/'exact-minimal-volume-807-modules-2421-proof-facets.tsv',D/'R3-exact-observed-original-cast-failure-source-receipt.json',D/'EXACT-R4-ODDPAY-ACTUAL-OBSERVED-CAST-CORRECTION-RECEIPT.json',D/'R4-only-observed-oddPay-one-cast-line.diff',D/'ACTUAL-R3-FAILED-JOB162352047030.log',W/'runtime-check.log',W/'lean.version',W/'fixed-pins.log',W/'actual-standard-path-normalization.json',W/'exact-807-standard-original-header-and-facet-check.log']
sums=W/(m+'.SHA256SUMS');sums.write_text(''.join(H(p)+'  '+p.name+'\n'for p in files))
out=W/('H3-FB-Actual-Original-HalfWidth-D0-Volume-One-Strict-Type-Independent-K-Dec29R4.tar.xz')
with tarfile.open(out,'w:xz')as t:
 for q in files+[sums]:t.add(q,arcname=q.name,recursive=False)
with tarfile.open(out)as t:
 assert all(hashlib.file_digest(t.extractfile(q.name),'sha256').hexdigest()==H(q)for q in files)
h=H(out);b=base64.b64encode(out.read_bytes()).decode();print('H3_ARTIFACT_BEGIN',out.name,out.stat().st_size,h,flush=True)
for i in range(0,len(b),3000):print('H3_ARTIFACT_CHUNK '+b[i:i+3000])
print('H3_ARTIFACT_END',h,flush=True)
print('ACTUAL_NEW_FB_D0_ORIGINAL_VOLUME_R4_ONE_K_TOTAL 1 1; other20 unstarted; no whole FB or cut',flush=True)
PY
