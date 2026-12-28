#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
SETUP5=$(mktemp "$RUNNER_TEMP/h3-pa5-immutable-recovery-only.XXXXXXXX")
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/16f74ebe468193cb09bc668f1beb2cb11ed90e49/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u2-seven-remaining-real-all-r-tests-with-actual-ordinary-proof-and-new-mixed-grid-and-nodal-budget-only-pa5.sh'
timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "$url" -o "$SETUP5"
test "$(wc -c < "$SETUP5")" -eq 4937
printf '%s  %s\n' '4ba7fabf3c4698249029dd7bb91c5555322578685f0bffa324c7ac08c4bc6353' "$SETUP5" | sha256sum -c -
python3 - "$SETUP5" <<'PYSETUP'
import sys,pathlib
p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); last=b'cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh\n'
assert b.endswith(last)and b.count(b'\n'+last)==1;pathlib.Path(str(p)+'.setup').write_bytes(b[:-len(last)])
PYSETUP
. "${SETUP5}.setup"
get a7816f7c09fdc0313644359b17fed746d5b61779 Returns/161646537007-H3-U2-PA5-Actual-Six-Original-Same-Mark-Row-And-Budget-20261228.tar.xz.b64.txt six-actual-already-paid 520000
python3 - <<'PYONEFINAL'
refs={'EveryNativeFullRankMarkedRawOwnerMatrixAndItsDirectionAugmentationTransformEntrywiseUnderOneFieldRelabellingSoTheFullUnroundedSuccessDoesNotNeedAContinuityHypothesisDec28': '851648231b22b7e88f4d9807d2cdb67642119cdd78004766c19c603eee34334a', 'EveryOneOfTheFourLiteralBeforemarkedOwnerEquationBlocksReadsTheOriginalMarkedTensorAndAllItsTrueOwnerComponentsExactlyDec28': 'b1083965e9b2ea0999375c76c95a5b88de6dfd548f3e012701da022d9ee8fa40', 'OnTheActualFullMarkedAnnihilatorTheSameOriginalSenderBudgetAlonePaysEveryAllRankAndOriginalOwnerDimensionInTheNativeZeroPrivateGaleConsumerDec28': 'e916c9d56b803599673809a5de4b9e8b24a5d0ad4f2020380a9129858209f4a2', 'OnlyThreeOriginalIntegerMatrixRankTestsAreNeededAtTheCanonicalAllRMarkedGaleChartAndTheirWholeTrueUnroundedPositiveMConditionIsStableUnderEveryComplexFieldSymmetryDec28': 'f13532ddab003e87e95dd77c47be825d86f2ad402cc103e705259368741a1238', 'TheActualPolynomialBeforeOwnerGroupMatrixOfAllTheOriginalNodalEquationsHasExactlyTheUnchangedSumOfTheActualOwnerPolarSpacesInItsPhysicalTopCoordinatesDec28': '7e0ba7de84ceaa10b01627c12951ca4f7ec9264777aa6857c2178bb1c4b86472', 'TheKernelOfTheGenuineBeforemarkedSenderMatrixIsIsomorphicToTheOriginalSumKernelOfItsTruePolarsAtTheSameCompleteNodalMarkingDec28': '3cc66cd1e224c69d4c72d1cd2ef60ef76d973bfba17c48bbd77ba361b582fcda'}
TOKEN='Finset.card_univ,nsmul_eq_mul] using room'
NEW_TOKEN='Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using room'
OLD='0ca390173531a50609ff0447a2551719d363ad528aeb898a0421b78ea6bb8709'
NEW='a08353327c9be1429f03d63adff970c1dcbc2ba6f3b5a4485fa4d3ed46f45bcd'
from pathlib import Path as P,PurePosixPath
import json,base64,hashlib,io,tarfile
p=P('capsule');j=json.load(open(p/'plan.json'));H=lambda b:hashlib.sha256(b).hexdigest();b=base64.b64decode(b''.join(P('six-actual-already-paid.download').read_bytes().split()),validate=True)
assert len(b)==382516 and H(b)=='caff0d29335bbfe92db98fd5fa2c9e4c6a0d713e93b0484193685a32d05d2f3d' and len(j['research_raw'])==59
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 a=t.getmembers();ns={m.name:m for m in a};assert len(ns)==len(a);assert all(m.isfile()and not PurePosixPath(m.name).is_absolute()and'..'not in PurePosixPath(m.name).parts for m in a);checks={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(checks)|{'SHA256SUMS'}and len(checks)==37
 for n,x in checks.items():
  v=t.extractfile(ns[n]).read();assert H(v)==x
  if n.startswith('accepted/')and n.endswith('.olean'):
   k=P(n).stem;assert refs[k]==x and k in j['order'] and k not in j['research_raw']and not(p/'raw'/(k+'.olean')).exists();(p/'raw'/(k+'.olean')).write_bytes(v);j['research_raw'][k]=x
assert len(j['research_raw'])==65 and set(refs)==set(j['order'][:-1]);name=j['order'][-1];z=j['expected'][name];f=p/'sources'/(name+'.lean');assert H(f.read_bytes())==OLD and z['source_sha256']==OLD and H((p/'audit'/(name+'.audit.lean')).read_bytes())==z['audit_sha256'];s=f.read_text();assert s.count(TOKEN)==1;f.write_text(s.replace(TOKEN,NEW_TOKEN));assert H(f.read_bytes())==NEW;z['source_sha256']=NEW
j.update(expected={name:z},order=[name],terminal=name,scope='Explicit Nat self-cast in the cardinal sums for the one original mixed-grid consumer only. Reuse all six accepted PA5 original matrix/ambient objects, zero source or audit reexecution for them.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('PA6_ONLY_ONE_REAL_GRID_TEST_AFTER_SIX_INDEPENDENT_MARKED_BUDGET_RECEIPTS_VERIFY_ALL_37_MEMBERS',len(j['research_raw']),len(j['order']),flush=True)
PYONEFINAL
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
