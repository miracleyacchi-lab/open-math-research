#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-pa6-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/112fcb1caaac9f335f20957e63c1298b3bd900e9/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-only-one-actual-full-r-unrounded-zero-private-mixed-grid-consumer-after-the-six-pa5-successes-pa6.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 5150
printf '%s  %s\n' '8051074d1ca0caa322837ae92b724865176eb27bb3d67bd6e2b69d0c682f2896' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get 33ac19f894780ee2af5a81fb4a9a4fa79bee522f H3-U2-Four-Direct-Full-r-Physical-Dimension-Permutation-Compact-Original-Marked-Open-And-All-Three-Tests-Only-After-The-Six-Verified-PA5-Raw-Inputs-Dec28.tar.xz four-next-original-rank-tests 7964
get e98a6677d76577ba5fa9f01ee493d878ed8dbf88 H3-U2-Seven-True-Open-Rank-Original-Sender-Sphere-Receipt-Common-Spectral-Point-And-Independent-Mark-Permutation-Candidates-With-Only-Two-Exact-Previously-Verified-Raw-Inputs-Dec28.tar.xz prior-compact-parent 50896
get 4633fb8895e3536ff227651534567f6200d5fb13 Returns/161638501999-H3-U2-R18-Actual-Four-Native-Same-Regular-Chart-20261228.tar.xz.b64.txt prior-open-and-poly 581512
get b0e0f8afad1e1277fc7dfe31d254d4e72265d821 Returns/161612224211-H3-U2-R13-Actual-First-Two-Unrounded-Preland-20261228.tar.xz.b64.txt prior-rank-span 203128
python3 - <<'PYFOURORIGINAL'
from pathlib import Path as P,PurePosixPath
import hashlib,tarfile,io,json,base64,gzip
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==65;H=lambda b:hashlib.sha256(b).hexdigest()
def read(bb):
 with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
  a=t.getmembers();ns={m.name:m for m in a};assert len(a)==len(ns)and all(m.isfile()and not PurePosixPath(m.name).is_absolute()and'..'not in PurePosixPath(m.name).parts for m in a)
  hs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(hs)|{'SHA256SUMS'}
  v={k:t.extractfile(ns[k]).read()for k in hs};assert all(H(v[k])==h for k,h in hs.items());return v
b=P('four-next-original-rank-tests.download').read_bytes();assert len(b)==7964 and H(b)=='879e34da2354494eda7ec1cd0dbef76a90c28fcd104c060dffd03c02d0b8db5e';files=read(b)
for n,x in files.items():dest=p/n;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(x)
for m in json.loads(files['four-exact-previously-accepted-physical-objects-only.json']):
 b=P(m['label']+'.download').read_bytes();b=base64.b64decode(b''.join(b.split()),validate=True)if m['base64']else b;assert len(b)==m['archive_bytes']and H(b)==m['archive_sha256'];members=read(b)
 for member,hash,size in m['objects']:
  k=P(member).stem;v=members[member];assert len(v)==size and H(v)==hash and k not in j['research_raw']and not(p/'raw'/(k+'.olean')).exists();(p/'raw'/(k+'.olean')).write_bytes(v);j['research_raw'][k]=hash
q=json.loads(files['four-new-full-r-actual-canonical-rank-and-owner-label-tests-no-local-genericity-supplier.json']);seen=set(j['research_raw']);std={l.split('\t',1)[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};assert len(seen)==69 and len(std)==4440 and len(q)==4
for n,m in q.items():
 assert set(m['imports'])<=seen|std,(n,set(m['imports'])-seen-std);assert n not in seen;seen.add(n)
 assert H((p/'sources'/(n+'.lean')).read_bytes())==m['source_sha256']and H((p/'audit'/(n+'.audit.lean')).read_bytes())==m['audit_sha256']
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Four newly consumed original full-r physical tests, no target recompiled: existing six PA5/E,polar,conjugation and row kernels already fixed; after verified preflight 69 exact prior research and 4440 standard. Not yet general zero-private supplier or official closure.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA7_ONLY_4_NEW_AFTER_6_PASS_4_ORIGINAL_SELECTED_PRIORS_69_4440',len(q),len(j['research_raw']),len(std),flush=True)
PYFOURORIGINAL
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
