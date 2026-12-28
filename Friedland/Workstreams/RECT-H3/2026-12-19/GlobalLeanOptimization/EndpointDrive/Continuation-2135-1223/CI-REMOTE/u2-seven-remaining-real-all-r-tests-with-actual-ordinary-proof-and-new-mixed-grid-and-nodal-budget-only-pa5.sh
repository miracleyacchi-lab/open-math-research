#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-pa4-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/c00ce782bfad3e67b3e2d5afdeb3b2a21001e62d/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-first-six-genuine-beforemarked-sending-and-receiving-tests-and-ordinary-grid-without-repeating-accepted-physical-providers-pa4.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 32668
printf '%s  %s\n' '47a8daf6cc9bbde415add01ee6eb6e36e18503b2a2d89a58511a02153b55764d' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get 5cad494db4d7644a1aeddaeba9cafaaa5f018373 H3-U2-Seven-Real-Remaining-All-r-Tests-And-The-Critical-Nodal-Dimension-And-Unrounded-Mixed-Grid-Endpoint-With-Two-Small-Existing-Proof-Receipts-Only-PA5-Dec28.tar.xz pa5-real-input 10484
get 222e8126242aba5ac131fdc6a1390ab975690fd9 Returns/161640696988-H3-U2-PA4-Actual-Original-Ordinary-Grid-Consumer-20261228.tar.xz.b64.txt real-pa4-grid 39000
get fdccdbb0a34c6b740fb27cb5a36b57c3932847c4 Returns/161605540414-H3-U2-Actions-Return.tar.xz.b64.txt prior-r12-only 336000
get a9773c6eb7c91475e9a3d1a1b5fc530dce172fcb H3-U2-Previously-Accepted-One-Exact-All-r-Native-Each-Actual-Nodal-Owner-At-Degenerate-Marks-Costs-No-More-Than-The-True-Seam-Original-Common64-Object-Dec28.tar.xz prior-seam-only 150564
python3 - <<'PYPA5'
from pathlib import Path as P,PurePosixPath
import json,hashlib,tarfile,io,base64,gzip
p=P('capsule');j=json.loads((p/'plan.json').read_text());assert len(j['research_raw'])==56;H=lambda x:hashlib.sha256(x).hexdigest()
def extract(bb):
 with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
  ns={m.name:m for m in t if m.isfile()};d={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(ns)==set(d)|{'SHA256SUMS'};data={}
  for n,h in d.items():
   q=PurePosixPath(n);v=t.extractfile(ns[n]).read();assert H(v)==h and not q.is_absolute()and'..' not in q.parts;data[n]=v
  return data
b=P('pa5-real-input.download').read_bytes();assert len(b)==10484 and H(b)=='588bd33dd32acb175408a11ffc3f436dda826ee0faf37d1a04d18418e8a97d66'
for n,v in extract(b).items():
 dst=p/n;assert not(p/'raw'/(dst.name.removesuffix('.audit.lean').removesuffix('.lean')+'.olean')).exists();dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(v)
pins=json.loads((p/'two-original-already-paid-nonduplicate-inputs-for-the-real-ambient-budget.json').read_text())['files'];pins.append(['real-pa4-grid','','',24392,'82d795b68caf3c2d92d3cae4c02667f974f5cead9f988dd260e5b9a4fd18a4a3','6fe43dfe119ac073f4063c72b27bb6cc11a74e238204f2f4b3c999697899a42d','accepted/'])
for label,cm,path,size,sha,h,pr in pins:
 b=P(label+'.download').read_bytes();b=base64.b64decode(b''.join(b.split()),validate=True) if label in ['prior-r12-only','real-pa4-grid']else b;assert len(b)==size and H(b)==sha;z=extract(b);sel=[(P(n).stem,v) for n,v in z.items() if n.startswith(pr) and n.endswith('.olean')and H(v)==h];assert len(sel)==1;k,v=sel[0];assert k not in j['research_raw']and not(p/'raw'/(k+'.olean')).exists();(p/'raw'/(k+'.olean')).write_bytes(v);j['research_raw'][k]=h
assert len(j['research_raw'])==59
q=json.loads((p/'seven-further-true-native-beforemarked-rows-and-full-grid-only.json').read_text());std={l.split('\t')[0] for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};prev=set(j['research_raw'])
for n,z in q.items():
 assert set(z['imports'])<=prev|std,(n,set(z['imports'])-prev-std);assert n not in prev;prev.add(n);assert H((p/'sources'/(n+'.lean')).read_bytes())==z['source_sha256']and H((p/'audit'/(n+'.audit.lean')).read_bytes())==z['audit_sha256']
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Only five PA4 residual original equation and same-mark rank consumers plus physical seam/budget and actual p0 shared full grid endpoint. One real ordinary full grid paid at PA4, never replayed; no independent general sections or cut counted.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*') if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA5_SELECTED_PHYSICAL_GENUINE_59_PRIOR_4440_STANDARD_7_NEW_ONLY',len(j['research_raw']),len(std),len(q))
PYPA5
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
