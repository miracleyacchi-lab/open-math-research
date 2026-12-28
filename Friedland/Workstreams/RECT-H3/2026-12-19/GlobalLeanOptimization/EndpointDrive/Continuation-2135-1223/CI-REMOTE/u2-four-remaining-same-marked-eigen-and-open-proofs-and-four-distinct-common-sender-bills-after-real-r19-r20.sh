#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-r19-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/92e19f8313a77aef3975dd7bd26ba96d813792e4/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-exact-native-eigenmark-supplier-shared-free-and-small-and-the-one-same-regular-spectral-physical-pzero-center-r19.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 48786
printf '%s  %s\n' '444e02d6bd2a12e311193212cd980b21827821f10af7790ee1643acb5fcdef86' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get 7d86e1a4bf8abae62d3afe7abd8f102a15b04c16 H3-U2-Four-True-Original-Same-Spectral-And-Open-Point-Remnants-After-Two-R19-Acceptances-For-Free-And-Small-Charts-Dec28.tar.xz true-four-changes 8624
get bb9b3f38283eeb4cc697e55a97775ca619ed1040 H3-U2-Only-The-Four-Shared-Original-Free-And-Small-Sender-And-Receiver-Bills-And-One-Full-r-Field-Orbit-After-R18-Open-Acceptance-FM1-Dec28.tar.xz four-different-common 6712
get 19176978412c0b1b3fd0148f8f161893638ceb0e Returns/161644605371-H3-U2-R19-Actual-Two-Original-Eigenmark-Providers-20261228.tar.xz.b64.txt accepted-r19-preserved 144000
python3 - <<'PYTWOANDSHARED'
from pathlib import Path as P,PurePosixPath
import json,base64,gzip,tarfile,io,hashlib
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==94;H=lambda b:hashlib.sha256(b).hexdigest()
def read(b,size,sha):
 assert len(b)==size and H(b)==sha
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();ns={v.name:v for v in ms};assert len(ns)==len(ms)and all(m.isfile()and not PurePosixPath(n).is_absolute()and '..'not in PurePosixPath(n).parts for n,m in ns.items());hs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(hs)|{'SHA256SUMS'};a={}
  for n,h in hs.items():v=t.extractfile(ns[n]).read();assert H(v)==h,n;a[n]=v
 return a
def install(a):
 for n,b in a.items():
  dst=p/n;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(b)
r20=read(P('true-four-changes.download').read_bytes(),8624,'144c941fd1385ab5d247e23983c588f935f7306ec85b7dc83621856cb821ddd5');fm=read(P('four-different-common.download').read_bytes(),6712,'981a414ab2ef0f1031eb1d954e3cdcffab609a3d3da67770c7006b04f30fa517')
pr=json.loads(r20['r19-only-two-original-providers-never-recompile.json']);ret=read(base64.b64decode(b''.join(P('accepted-r19-preserved.download').read_bytes().split()),validate=True),pr['archive_bytes'],pr['archive_sha256']);assert len(ret)==13;rr={P(n).stem:v for n,v in ret.items()if n.startswith('accepted/')and n.endswith('.olean')};assert len(rr)==2
for n,v in rr.items():assert n not in j['research_raw']and H(v)==pr['objects'][n]and not (p/'raw'/(n+'.olean')).exists();(p/'raw'/(n+'.olean')).write_bytes(v);j['research_raw'][n]=H(v)
install(r20);install(fm);q=json.loads(r20['four-same-actual-unrounded-and-spectral-complex-point-corrections-next-only.json']);b=json.loads(fm['four-shared-physical-supplier-read-and-full-r-field-orbit-left-after-true-open-accepted.json']);assert len(q)==4 and len(b)==4 and not set(q)&set(b);q.update(b)
std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};seen=set(j['research_raw']);assert len(seen)==96 and len(std)==4440
for n,a in q.items():
 assert set(a['imports'])<=seen|std,(n,set(a['imports'])-seen-std);assert n not in seen;seen.add(n);assert H((p/'sources'/(n+'.lean')).read_bytes())==a['source_sha256']and H((p/'audit'/(n+'.audit.lean')).read_bytes())==a['audit_sha256']
j.update(order=list(q),expected=q,terminal=list(q)[3],scope='After the true regular spectral and joint direction open modules passed strict/audit/K, only four unresolved original no-free-chart obligations plus four distinct shared actual sender bills and full-mark field conjugacy. 96 accepted research imports, 4440 standard all facets checked. No official closure or original proof replay.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');ls=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in ls));print('R20_NEW_TRUE_REGULAR4_SHARED4_ONLY_96_PRIOR_RESEARCH_4440_STANDARD_ALL_FACETS',len(q),len(rr),len(j['research_raw']),len(std),flush=True)
PYTWOANDSHARED
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
