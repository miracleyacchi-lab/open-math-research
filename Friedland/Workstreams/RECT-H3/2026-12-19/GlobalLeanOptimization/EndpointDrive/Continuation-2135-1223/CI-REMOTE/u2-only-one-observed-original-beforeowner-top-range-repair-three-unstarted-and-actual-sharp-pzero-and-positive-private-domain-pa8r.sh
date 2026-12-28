#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-pa8-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/ac82af0096330d19840974ecdc17139a7fbafc34/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-actual-polar-pullback-and-augmented-beforemarked-original-rank-three-bidirectional-payments-on-the-same-full-marking-4-pa8.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 8298
printf '%s  %s\n' 'f1aa68e8bcdec9e29eda9f85dea873d143c0479a5cb8d0b17296f5dabb45725a' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get 1a2a0f9d77d4ef8449ef0e0281c89f5fb6110a6b H3-U2-One-Original-Top-Span-Transport-Repair-Three-Downstream-Physical-Bills-And-The-Sharp-True-Positive-Private-Higher-Than-Four-Defect-Domain-Without-Any-Global-Claim-Dec28.tar.xz small-one-fixed-three-real-unstarted-and-one-physical-boundary 9528
python3 - <<'PA8RONE'
from pathlib import Path as P,PurePosixPath
import hashlib,tarfile,io,json,base64,gzip
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==74;H=lambda b:hashlib.sha256(b).hexdigest()
def read(bb):
 with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
  a=t.getmembers();ns={m.name:m for m in a};assert len(a)==len(ns)and all(m.isfile()and not PurePosixPath(m.name).is_absolute()and'..'not in PurePosixPath(m.name).parts for m in a)
  hs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(hs)|{'SHA256SUMS'}
  v={k:t.extractfile(ns[k]).read()for k in hs};assert all(H(v[k])==h for k,h in hs.items());return v
b=P('small-one-fixed-three-real-unstarted-and-one-physical-boundary.download').read_bytes();assert len(b)==9528 and H(b)=='0d8c198d72a040e1431a5e6a4831e2f58054e2d80bbd46468b6899988786ab08';ds=read(b);q=json.loads(ds['four-true-physical-roster-payments-and-one-source-only-exact-adaptive-positive-private-boundary.json']);assert list(q)[1:]==j['order']and len(q)==5;seen=set(j['research_raw']);std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};assert len(std)==4440
for k,z in q.items():
 assert k not in seen and set(z['imports'])<=seen|std,(k,set(z['imports'])-seen-std);seen.add(k)
 for kind,ky,ext in [('sources','source_sha256','.lean'),('audit','audit_sha256','.audit.lean')]:
  nm=kind+'/'+k+ext;v=ds[nm];assert H(v)==z[ky];f=p/nm
  if k in j['order']:
   assert H(f.read_bytes())==j['expected'][k][ky]
   if not k.startswith('TheRealSameMarkedOriginal'):assert H(f.read_bytes())==H(v)
  f.write_bytes(v)
j.update(order=list(q),expected=q,terminal=list(q)[-1],scope='Actual native PA8 returned no accepted object: first genuine range transport corrected for additive zero row, explicit physical rank graph let and correct finite-dimensional pullback codomain. Last three were never started and are unchanged. Independent Init-only exact true higher p0 versus positive-p numerical roof, no physical or official acceptance from arithmetic alone.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA8R_ONE_FIXED_THREE_UNSTARTED_PLUS_DISTINCT_EXACT_INIT_ADAPTIVE_ORIGINAL_ROOF',len(j['research_raw']),len(std),len(q),flush=True)
PA8RONE
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
