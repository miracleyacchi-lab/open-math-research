#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-pa7-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/b572a8340bad8f852a68e1b78435d3715e88676d/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-four-new-original-all-r-owner-dim-and-single-open-with-every-real-r-label-relabel-after-six-paid-pa7.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 4793
printf '%s  %s\n' '4e2a916303265049e653640c2fcdb3b8a8bdc9b5b1e81d748ebd887f6575f072' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get ab7083b7c0aa0a35962741b444676bd9b945edfc Returns/161653587714-H3-U2-PA7-Actual-Three-Original-All-r-Owner-Dim-And-Open-20261228.tar.xz.b64.txt three-original-all-r-accepted 203000
get c26e0e4ed0a9a362e0fa5dfb1a0697df5753d7b4 H3-U2-Only-The-Original-Finite-Label-Permutation-Split-Into-Exact-Column-Identity-Transport-Of-The-Real-Nodal-And-Augmented-Rows-And-One-Three-Test-Tail-After-Three-PA7-Successes-Dec28.tar.xz original-three-split-on-the-same-row-labels 3236
python3 - <<'PA7RREAL'
r1={'EveryActualRankManyLabelGetsExactlyItsOriginalPolarDimensionFromTheSingleRelabelledNativeSendingMatrixBudgetAndTheTrueNonfloorGeometryItselfForcesPositiveMDec28': '8d0ffb1236c7ac96b013eae5659a9b74b21a703074e831ac3c2f290443c3b6eb', 'OnTheEntireOriginalRankManyMarkedPairsTheRealSenderAndTopAugmentedReceiverBeforeOwnerGroupMatricesGiveOneOpenWholeMixedConditionWithoutMovingKernelOrQuotientBasesDec28': '5fbe7a3f8d56a4bbfa2c18cab29abe6c4e6183a47d52a348f1e82804ed6a6589', 'OneOriginalSphereInTheFullSendingTupleTurnsAllThreeNativeWholeMarkTestsIntoOneActualOpenConditionWithoutAUniformMovingKernelBasisDec28': 'd3f97a0fbcc1e473920ae08cc8aebd6b1b4b7024570c1cd9e84f84e25c210427'}
from pathlib import Path as P,PurePosixPath
import hashlib,tarfile,io,json,base64,gzip
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==69;H=lambda b:hashlib.sha256(b).hexdigest()
def read(bb):
 with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
  a=t.getmembers();ns={m.name:m for m in a};assert len(a)==len(ns)and all(m.isfile()and not PurePosixPath(m.name).is_absolute()and'..'not in PurePosixPath(m.name).parts for m in a)
  hs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(hs)|{'SHA256SUMS'}
  v={k:t.extractfile(ns[k]).read()for k in hs};assert all(H(v[k])==h for k,h in hs.items());return v
b=base64.b64decode(b''.join(P('three-original-all-r-accepted.download').read_bytes().split()),validate=True);assert len(b)==150120 and H(b)=='2d13af8241ebef589fca222243cfb327fdbe96bcb3036c2e4571f05a46d3e9fb';rs=read(b);assert len(rs)==19;assert set(r1) <= set(j['order']) and len(j['order'])==4
for n,x in r1.items():
 v=rs['accepted/'+n+'.olean'];assert H(v)==x and n not in j['research_raw'];dst=p/'raw'/(n+'.olean');assert not dst.exists();dst.write_bytes(v);j['research_raw'][n]=x
b=P('original-three-split-on-the-same-row-labels.download').read_bytes();assert len(b)==3236 and H(b)=='7cba4a81ae778b9998dd40ca45698966bdcc8e10e872a4ff488cfccc9c750184';src=read(b);q=json.loads(src['only-unpaid-relabel-split-as-fixed-vector-kernel-original-nodal-and-aug-rows-and-finite-conjunction.json']);std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};seen=set(j['research_raw']);assert len(seen)==72 and len(std)==4440 and len(q)==3 and not set(q)&set(r1);assert list(q)[-1] in j['order']
for n,z in q.items():
 assert n not in seen and set(z['imports'])<=seen|std,(n,set(z['imports'])-seen-std);seen.add(n)
 for kind,ky,ext in [('sources','source_sha256','.lean'),('audit','audit_sha256','.audit.lean')]:
  nm=kind+'/'+n+ext;v=src[nm];assert H(v)==z[ky];(p/nm).write_bytes(v)
j.update(order=list(q),expected=q,terminal=list(q)[-1],scope='After PA7 three actual physical dimensions/true open proofs, only the one failed permutation is divided into an explicit same-column identity kernel for arbitrary row permutations, the actual source/augmented rows with original constraints, and an opaque finite conjunction. No accepted PA7 proof runs again.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA7R_ONLY_REAL_UNPAID_PERMUTATION_PRESERVES_ALL_OWNER_DIRECTION_COLUMNS',len(j['research_raw']),len(std),len(q),flush=True)
PA7RREAL
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
