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
get 5ec25696ed49523bb7f2eef96346df552cb96a21 H3-U2-Actual-Beforemarked-Three-Tests-Forward-And-Reverse-With-All-Two-Original-Pencil-Ranks-Plus-One-Remainder-Fourteen-Exact-Physical-Elimination-WIP-Dec28.tar.xz next-four-original-bidirectional 8032
get 4b18f5be960106ea1f30fedc6424a5c9c581ebc5 Returns/161633249023-H3-U2-R17-Actual-Five-Original-Regular-Transforms-20261228.tar.xz.b64.txt return-161633249023 551808
get 7cc003f97fab887d9d6683d2a9c48212e23af6c3 Returns/161628239197-H3-U2-R15b-Actual-Original-Dependent-Sum-Kernel-20261228.tar.xz.b64.txt return-161628239197 95392
get 71e4e8532b77653e8d3ba3e089675ffba3306623 Returns/161648716000-H3-U2-R20-Actual-Four-Original-Regular-Chart-Transforms-20261228.tar.xz.b64.txt return-161648716000 316688
get e9b6c70f51b5a2c00f6bc3083471409bd5b2133f Returns/161653587575-H3-U2-PA6-Actual-Original-Mixed-Grid-Consumer-20261228.tar.xz.b64.txt return-161653587575 98024
get ab7083b7c0aa0a35962741b444676bd9b945edfc Returns/161653587714-H3-U2-PA7-Actual-Three-Original-All-r-Owner-Dim-And-Open-20261228.tar.xz.b64.txt return-161653587714 300240
python3 - <<'PA8VERIFY'
refs={'return-161633249023': {'job': '161633249023', 'commit': '4b18f5be960106ea1f30fedc6424a5c9c581ebc5', 'url': 'Returns/161633249023-H3-U2-R17-Actual-Five-Original-Regular-Transforms-20261228.tar.xz.b64.txt', 'bytes': 275904, 'sha': '58e61e222f0dd5516a7fade07fab9e04a23095546dd62721f80407273ba7f84c', 'objects': [['accepted/NativeReceiverConstraintGraphRankIncreaseIsExactlyTheUnroundedAddedPhysicalSpanMinusTheSameOriginalReceiverSumWithoutChoosingAnyOwnerBasisAtVariableMarksDec28.olean', '39a482a930234ab6a4d1f9e2637808b0bbd19d3303599d9f89fdd7d95dfd9dab', 265216]]}, 'return-161628239197': {'job': '161628239197', 'commit': '7cc003f97fab887d9d6683d2a9c48212e23af6c3', 'url': 'Returns/161628239197-H3-U2-R15b-Actual-Original-Dependent-Sum-Kernel-20261228.tar.xz.b64.txt', 'bytes': 47696, 'sha': '26098ebe650f2a39b101630b4cf413c7c8eaa52124bc2af550b3a3790eaef266', 'objects': [['accepted/TheKernelOfTheActualOwnerwiseSumAndTheUnroundedSenderSubmoduleInTheOriginalGridConsumerHaveExactlyTheSameLinearDirectionsDec28.olean', '59e66d03a6f37adfbdde03aabe8740ae7b33d32f4b3923375efb5d7ab29d4972', 168728]]}, 'return-161648716000': {'job': '161648716000', 'commit': '71e4e8532b77653e8d3ba3e089675ffba3306623', 'url': 'Returns/161648716000-H3-U2-R20-Actual-Four-Original-Regular-Chart-Transforms-20261228.tar.xz.b64.txt', 'bytes': 158344, 'sha': 'e38e93882e4511bd838f09a3ee49bf73f9017ca82db2e67d9b689bf7c46c84b3', 'objects': [['accepted/TheActualSumOfTheOriginalOwnerSubtypeMapsHasExactlyTheirJointSpanBeforeAnySpecializationDec28.olean', '5de3af13367bea35ba305c9585c7ade8852751aa4e8f2cf9ebe9a8231c6bfb9f', 83472]]}, 'return-161653587575': {'job': '161653587575', 'commit': 'e9b6c70f51b5a2c00f6bc3083471409bd5b2133f', 'url': 'Returns/161653587575-H3-U2-PA6-Actual-Original-Mixed-Grid-Consumer-20261228.tar.xz.b64.txt', 'bytes': 49012, 'sha': '2370857169960f4810bef497eeb3c66ee95713b86dec0b7fd9ef121bc319d510', 'objects': [['accepted/AtOneTrueCommonRankManyMarkingTheExactSameOriginalLocalZeroPrivateFourteenForEveryMixedRosterAndTheUnroundedJointCardinalBudgetDirectlyCloseTheGenuineGridDec28.olean', 'dd9c0b077eb5609fd7d75ed4fe0641bff952917a7584d85b82cf11e81ed5f9dd', 173408]]}, 'return-161653587714': {'job': '161653587714', 'commit': 'ab7083b7c0aa0a35962741b444676bd9b945edfc', 'url': 'Returns/161653587714-H3-U2-PA7-Actual-Three-Original-All-r-Owner-Dim-And-Open-20261228.tar.xz.b64.txt', 'bytes': 150120, 'sha': '2d13af8241ebef589fca222243cfb327fdbe96bcb3036c2e4571f05a46d3e9fb', 'objects': [['accepted/EveryActualRankManyLabelGetsExactlyItsOriginalPolarDimensionFromTheSingleRelabelledNativeSendingMatrixBudgetAndTheTrueNonfloorGeometryItselfForcesPositiveMDec28.olean', '8d0ffb1236c7ac96b013eae5659a9b74b21a703074e831ac3c2f290443c3b6eb', 250960]]}}
select=['TheRealSameMarkedOriginalNodalOwnerSumInTheGaleGridConsumerIsExactlyTheTopOnlyPullbackOfTheActualBeforeOwnerGroupPolynomialMatrixAndItsAugmentedRankPaysFourteenDec28', 'OnOneOriginalMarkingTheThreeActualBeforeOwnerGroupTestsGiveTheSameNativeGaleKernelDimensionReceiverQuotientAndEveryTrueUnroundedFourteenForThatRosterDec28', 'AtTheSameRankManyOriginalPairsTheOriginalNodalFourPaymentsGiveAllThreeActualSenderReceiverAndAugmentedBeforeOwnerGroupTestsInTheReverseDirectionBeforeAnyOtherLabelIsChosenDec28', 'OneCommonOriginalRankManyCoefficientListPassingPreciselyTheThreeGenuineUnroundedMatrixTestsForEveryOrderedOwnerPairReturnsTheActualZeroPrivateV24GridDec28']
from pathlib import Path as P,PurePosixPath
import hashlib,tarfile,io,json,base64,gzip
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==69;H=lambda b:hashlib.sha256(b).hexdigest()
def read(bb):
 with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
  a=t.getmembers();ns={m.name:m for m in a};assert len(a)==len(ns)and all(m.isfile()and not PurePosixPath(m.name).is_absolute()and'..'not in PurePosixPath(m.name).parts for m in a)
  hs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(hs)|{'SHA256SUMS'}
  v={k:t.extractfile(ns[k]).read()for k in hs};assert all(H(v[k])==h for k,h in hs.items());return v
b=P('next-four-original-bidirectional.download').read_bytes();assert len(b)==8032 and H(b)=='1b1371ed76dceddc1473b10f80ce81464daad258ca9855c71e45c55c218e4b60';ds=read(b);q0=json.loads(ds['four-original-marked-source-rules-are-conditional-or-equivalences-pending-strict.json'])
for key,rs in refs.items():
 b=base64.b64decode(b''.join(P(key+'.download').read_bytes().split()),validate=True);assert len(b)==rs['bytes']and H(b)==rs['sha'];dm=read(b)
 for nm,h,ln in rs['objects']:
  k=P(nm).stem;v=dm[nm];assert len(v)==ln and H(v)==h and k not in j['research_raw'];dst=p/'raw'/(k+'.olean');assert not dst.exists();dst.write_bytes(v);j['research_raw'][k]=h
q={n:q0[n]for n in select};std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};seen=set(j['research_raw']);assert len(std)==4440 and len(seen)==69+sum(len(r['objects'])for r in refs.values())
for n,z in q.items():
 assert n not in seen and set(z['imports'])<=seen|std,(n,set(z['imports'])-seen-std);seen.add(n)
 for kind,key,suffix in [('sources','source_sha256','.lean'),('audit','audit_sha256','.audit.lean')]:
  nm=kind+'/'+n+suffix;v=ds[nm];assert H(v)==z[key];(p/nm).write_bytes(v)
j.update(order=list(q),expected=q,terminal=list(q)[-1],scope='Only new genuine all-label reduced original premarking to physical nodal-space forward and reverse operators; actual previously accepted kernel, whole sender, real receiver graph, and actual coset delta reused without frontends. Nothing about whole U2 counted yet.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA8_ACTUAL_NATIVE_SHAPE_RANK_AND_SAME_CRITICAL_WHOLE_MARKING',len(j['research_raw']),len(std),len(q),flush=True)
PA8VERIFY
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
