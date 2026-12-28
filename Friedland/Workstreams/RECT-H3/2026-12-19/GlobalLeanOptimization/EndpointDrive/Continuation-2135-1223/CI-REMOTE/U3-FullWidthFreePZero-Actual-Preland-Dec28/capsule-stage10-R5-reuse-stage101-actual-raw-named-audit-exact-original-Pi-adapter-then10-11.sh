#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
script_file=$(readlink -f "$0"); script_sha=$(sha256sum "$script_file"|cut -d' ' -f1)
[[ "$script_sha" == "$CAPSULE_SHA" ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-u3-full-free-pzero.XXXXXXXX")
mkdir -p "$W/cap/base/raw" "$W/results"
INDEX_COMMIT=bc875d959442b4253346919639c421f9c6d119ad
INDEX_PATH=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/exact-free-preland-on-u2-r4-donor-and-standard-index.json
INDEX_SHA=283819dc108f111cae0d82c093d58aaa01be6ceb60267b9b8793ae6dc02918da
cd "$W"
df -Pk "$W"; grep -E '^Mem(Total|Available):' /proc/meminfo
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9500000)}'
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$INDEX_COMMIT/$INDEX_PATH" -o pinned-index.json
printf '%s  pinned-index.json\n' "$INDEX_SHA" | sha256sum -c -
python3 - "$W" <<'FETCH'
import hashlib,json,pathlib,base64,subprocess,tarfile,re,sys,io
w=pathlib.Path(sys.argv[1]); cap=w/'cap'; index=json.loads((w/'pinned-index.json').read_text())
H=lambda b:hashlib.sha256(b).hexdigest()
def get(commit,path):
 assert re.fullmatch(r'[0-9a-f]{40}',commit) and not path.startswith('/') and '..' not in pathlib.PurePosixPath(path).parts
 assert re.fullmatch(r'[A-Za-z0-9_./-]+',path),path
 # A prior job observed repeated transient 503 before any Lean. Try the
 # exact immutable public raw URL, then the official public Contents API
 # raw representation of the identical fixed commit/path. The caller
 # always checks original archive SHA and every member; never bypass it.
 common=['curl','--proto','=https','--tlsv1.2','-fsSL','--retry','3','--retry-delay','3','--max-time','180']
 url=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{commit}/{path}'
 try:
  return subprocess.check_output(common+[url])
 except subprocess.CalledProcessError:
  print('TRANSIENT_RAW_CDN_FALLBACK_TO_PINNED_PUBLIC_CONTENTS',commit,path,flush=True)
  url=f'https://api.github.com/repos/miracleyacchi-lab/open-math-research/contents/{path}?ref={commit}'
  return subprocess.check_output(common+['-H','Accept: application/vnd.github.raw+json','-H','X-GitHub-Api-Version: 2022-11-28',url])
def unpack(b):
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  out={}
  for m in t.getmembers():
   z=pathlib.PurePosixPath(m.name);assert m.isfile() and not z.is_absolute() and '..' not in z.parts and m.name not in out,m.name
   out[m.name]=t.extractfile(m).read()
  sums={n:h for h,n in (row.split('  ',1) for row in out['SHA256SUMS'].decode().splitlines())}
  assert set(sums)==set(out)-{'SHA256SUMS'},(set(out)-set(sums),set(sums)-set(out))
  for n,h in sums.items():assert H(out[n])==h,n
  return out

# The earlier selected raw passed actual doCheck/K/nine named axioms. Reuse
# the returned object exactly; never fetch/replay the old 44 donors again.
bb=base64.b64decode(b''.join(get('6668499e8f71445e69a8578d4ae377cc2f5d6498','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-Pzero-R9-Only-Observed-Dependent-TrueRow-Roster-Reindex-And-Reuse-Actual-Stage1-Dec28.tar.xz.b64').split()),validate=True)
assert len(bb)==28876 and H(bb)=='5aa2fe8d672e852af994bfb28fc32691109f6ecef314722ea632d968721dd89c'
pack=unpack(bb)
for n,b in pack.items():
 dest=cap/n;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();dest.write_bytes(b)
selected_parts=[
 ('56b0f11d3016fe7227b34951506a4befc64c93af','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161592000578-H3-Actual-Original-Free-Row-Native-Pzero-Selected-Old-Roots-On-Checked-U2-R4-Kernel-Replay-Independent-K-Dec28.tar.xz.part000.b64.txt',600000,'dded8d11675723a9ab131a7a3a8f7cb2767be2d968a5f6ddd8cda89ef012aa08'),
 ('57249a6b0d5024732a4e8c7cde2fa4f3eb28f207','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161592000578-H3-Actual-Original-Free-Row-Native-Pzero-Selected-Old-Roots-On-Checked-U2-R4-Kernel-Replay-Independent-K-Dec28.tar.xz.part001.b64.txt',600000,'bf4454bb605f8410f398cc10e0a597ebdec1c884545fd6d400b81dc300c86e71'),
 ('62f6348cc2156bc9ec11e09614dc445c318adabd','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161592000578-H3-Actual-Original-Free-Row-Native-Pzero-Selected-Old-Roots-On-Checked-U2-R4-Kernel-Replay-Independent-K-Dec28.tar.xz.part002.b64.txt',349824,'b27a2c3dd42ae7115d4fdf990d90a6e04991e5a72dc4f35c663ca50c27d52ffb')]
bb=b''
for commit,path,size,sha in selected_parts:
 b=base64.b64decode(b''.join(get(commit,path).split()),validate=True)
 assert len(b)==size and H(b)==sha,path;bb+=b
assert len(bb)==1549824 and H(bb)=='3dda4711a8a5f01f8f46e302da2d2a07148461a84bc98d5b4b550029f2c53189'
old=unpack(bb);assert len(old)-1==19
assert old['R4-EXACT-25-BASE-RAW.json']==pack['R4-EXACT-25-BASE-RAW.json']
sel='SelectedActualOriginalFreeNativePrecutAndCutsOnExactU2R4Dec28.olean'
assert H(old[sel])=='ae1243a37e3b3fd57018fa47b1245d2a0f4d82409e0a2f1811c7ae5061e1b2da'
assert b'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE 138' in old['SELECTED-KERNEL-REPLAY.log']
assert b'Exit status: 0' in old['SELECTED-INDEPENDENT-K.log']
axioms=json.loads(old['selected-axioms.json']);assert len(axioms)==9 and all(set(x)<= {'propext','Classical.choice','Quot.sound'} for x in axioms.values())
(w/'results'/sel).write_bytes(old[sel])
prev=old[sel+'.selected.tsv'];assert len(prev.splitlines())==138
(cap/'old-selected-138-exact-names.txt').write_text('\n'.join(x.split('\t',1)[1] for x in prev.decode().splitlines())+'\n')
(w/'results'/'REUSED-EXACT-SELECTED-OLD-ROOTS.json').write_text(json.dumps({'source_job':161592000578,'archive_sha256':H(bb),'raw_sha256':H(old[sel]),'selected_kernel_checked':138,'nine_named_axioms':axioms,'replayed_again':False},indent=2)+'\n')
print('REUSED_ACTUAL_OLD_SELECTED_RAW_NO_REPLAY',H(old[sel]),flush=True)
# Reuse the actual fully checked stage1 raw from the previous job. Never
# compile or independently re-check it again. Its earlier evidence is fixed.
bb=base64.b64decode(b''.join(get('108d51e117255ed85d7c1afcb8f837919d9b348f','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161624949803-H3-Actual-Free-Native-Preland-R8-Frontend-Stage-1-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt').split()),validate=True)
assert len(bb)==143696 and H(bb)=='ddcafd23d7c6718a801069e3b04fbb6a217759ecf739a2c9579187d48ca06eb9'
stage1=unpack(bb);assert len(stage1)-1==16
m1='ActualFreeNativeFullWidthBankAndAllOriginalRawAnchorCutsWithSameFreeRowsDec28R4'
assert H(stage1[m1+'.olean'])=='f26e152389e284067a110941149473267947360ec7f8fbdf2a6a7ea791b2f911'
assert stage1[m1+'.lean']==pack[m1+'.lean']
assert b'Exit status: 0' in stage1[m1+'-STRICT.log'] and b'Exit status: 0' in stage1[m1+'-INDEPENDENT-K.log']
a=json.loads(stage1[m1+'-EXACT-TYPES-AXIOMS.json'])
assert a['exact_type_examples']==2 and len(a['axioms'])==5 and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in a['axioms'].values())
(w/'results'/(m1+'.olean')).write_bytes(stage1[m1+'.olean'])
(w/'results'/'REUSED-ACTUAL-STAGE1-RECEIPT.json').write_text(json.dumps({'job':161624949803,'archive_sha256':H(bb),'raw_sha256':H(stage1[m1+'.olean']),'type_axioms':a,'recompiled':False},indent=2)+'\n')
print('REUSED_EXACT_ACTUAL_STAGE1_RAW',H(stage1[m1+'.olean']),'NO_RECOMPILATION',flush=True)
# Both original preland frontends passed their exact types/axioms/K.
# Stage2 now restored byte-exactly, so neither stage1 nor stage2 is rebuilt.
bb=base64.b64decode(b''.join(get('54ee1664ff9f8d2c5df31033b2b144c38a0f3bb0','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161630682826-H3-Actual-Free-Native-Preland-R9-Frontend-Stage-2-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt').split()),validate=True)
assert len(bb)==201000 and H(bb)=='07f5ce05280e2e6b0021ffe862a1213936c35ab1efd7fe4e312af9d993a4cfca'
stage2=unpack(bb);assert len(stage2)-1==19
m2='OneGenuineFullWidthFreeNativePrecutAndItsSelectedZeroPrivateSenderAndReceiverDirectionsAllUseTheSameOriginalRawAnchorAndFreeArrayDec28R4'
assert H(stage2[m2+'.olean'])=='e88c3a1ca399a444b21384bcfece6413356b2c94ab7b058e18a181f7d3345be8'
assert stage2[m2+'.lean']==pack[m2+'.lean']
assert b'Exit status: 0' in stage2[m2+'-STRICT.log'] and b'Exit status: 0' in stage2[m2+'-INDEPENDENT-K.log']
a=json.loads(stage2[m2+'-EXACT-TYPES-AXIOMS.json'])
assert a['exact_type_examples']==1 and len(a['axioms'])==1 and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in a['axioms'].values())
(w/'results'/(m2+'.olean')).write_bytes(stage2[m2+'.olean'])
(w/'results'/'REUSED-ACTUAL-STAGE2-RECEIPT.json').write_text(json.dumps({'job':161630682826,'archive_sha256':H(bb),'raw_sha256':H(stage2[m2+'.olean']),'type_axioms':a,'recompiled':False},indent=2)+'\n')
print('REUSED_EXACT_ACTUAL_STAGE2_RAW',H(stage2[m2+'.olean']),'NO_RECOMPILATION',flush=True)
# Read the exact preceding stage3 and stage4 ordinary proof returns once
# actual strict/types/std3/K have passed; never regenerate either.
for stage,commit,path,size,sha,record_count,stem,raw_sha,types in [
 (3,'bba4eea7f7e0b11e5dc7f5c8ece791e83527ee25','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161644605507-H3-Actual-Free-Native-Physical-Graph-R3-Stage-3-Same-Original-Raw-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',255088,'8db3b9e2182f04abb02127d2cbeca7bebf96ced64249b5efbc320b21d12ebcef',18,'ActualFullWidthFreePZeroAllOwnerSpacesReadFromOneRawAnchorAndFreeArrayWithExactSenderAndReceiverAndAllDirectionsDec28R3','2b265f5e5a44af154ac9afee9585379368badd42ee6aceb406b0041b4d52059f',7),
 (4,'1154ecbec64a68ff652a07be8f76f5c5461c15c6','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161664537477-H3-Actual-Free-Native-R6-Physical-Graph-Rank-And-Polynomial-Augmentation-Stage-4-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',209680,'4124b170bf585bfc31d9b5bb864eabe08a4491834e656be5318ffa88b460a65a',22,'ActualFullWidthFreeGaleCutMatrixTopOnlyRangeIsTheSameAllOriginalOwnerPlanesAtExactlyTheUnchangedRawArrayDec28R4','2cd9396500ba026cb7583aa5d8558c36f88573c96a5ecaf8e5011dcafb0a1b15',10),
 (5,'dc31d8d601c1e830798080c784cea0e6d2931b81','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161671377882-H3-Actual-Free-Native-Rank-Stage5-R2-And-Exact-Transport-Stage-5-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',119992,'f5a6e951df942b10e9bdc7944c4386bf710bb3608ab63bf1d60bd6978fe97752',21,'ActualFullWidthFreeRawGraphRankIsTheWholeOriginalBottomBillPlusItsTruePhysicalOwnerSumAtTheSameUnroundedLDec28R4','2bbe250c7b8a9ba4a496cdfc0fd461dea82ab35b6e2db31d7eb4e15d007a9959',5),
 (6,'b66f0e9ef35e3da5a98e6a655087b1c06d324dc1','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161679274567-H3-Actual-Free-Native-Stage6-R3-And-Stage7-Compact-Stage-6-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',167136,'a684899ebe2b5a694d1719efef13bba7a037b79099aed9fa4c8855fae8b7f61a',20,'OneActualFullWidthFreePrelandHasAllNativeGraphRankBillsAndEveryProjectiveSenderDirectionRaisedToFullRowRankOnTheSameFreeRawTableDec28R3','a9af7b1bb7f74ae98bdbff8bf92087f6b32d6c58e8f64b5a12a028fe4b482b40',5),
 (7,'cf4b7e1df7b826f24d31dedbd0d555b7b94e24d3','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161679274567-H3-Actual-Free-Native-Stage6-R3-And-Stage7-Compact-Stage-7-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',121468,'5a31be8e1e0508dc9678fea57f13e8493da28c707d27eedeb5fc8f68b4e27a61',20,'ActualFullWidthFreePZeroOriginalNativeGraphAndAugmentedAllSenderDirectionRankPredicateIsOpenOnTheOneUnchangedRawLDec28R2','4c1a5f2c830df5ff309b728917fe4108f26790d7870b437e31c2cb1547d4de1b',7),
 (8,'4fac17ed63462652e41c3cd7be08188aa45a90c8','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161689567881-H3-Actual-Free-Native-Same-Regular-Original-Physical-Raw-Stage-8-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',117564,'ca6f05e92c54c958a3826f6c0db2c429cf1f45594b1535cc48c6ca2c16245605',21,'OneActualFullWidthFreePZeroNativeRawTableHasTheWholeRegularSpectrumAndAllOriginalOwnerAndAugmentedRankBillsOnTheSamePhysicalPrelandDec28','1f19058b4ae4252ecea24529b27042eb2c08334c871f6b2144eb29f1b01d9f46',3),
 (9,'3609a0546d68ddf55a8c4b7d9f79e5dd263716b1','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161709628791-H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-9-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',212044,'f72c202427e42d86796b9b15a78d3fb168f55229338e245ddbe092c03c56424f',27,'AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2','b5ce4daa1767c43df9efeaf4ce52bb995ef16791ef3e80c57916503135cdda8d',4)]:
 bb=base64.b64decode(b''.join(get(commit,path).split()),validate=True)
 assert len(bb)==size and H(bb)==sha
 fs=unpack(bb);assert len(fs)-1==record_count
 assert H(fs[stem+'.olean'])==raw_sha
 assert b'Exit status: 0' in fs[stem+'-STRICT.log'] and b'Exit status: 0' in fs[stem+'-INDEPENDENT-K.log']
 a=json.loads(fs[stem+'-EXACT-TYPES-AXIOMS.json']);assert a['exact_type_examples']==types and len(a['axioms'])==types and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in a['axioms'].values())
 (w/'results'/(stem+'.olean')).write_bytes(fs[stem+'.olean'])
 (w/'results'/f'REUSED-ACTUAL-STAGE{stage}-RECEIPT.json').write_text(json.dumps({'archive_sha256':sha,'raw_sha256':raw_sha,'types_axioms':a,'recompiled':False},indent=2)+'\n')
 print('REUSED_REAL_K_STAGE_RAW',stage,raw_sha,flush=True)
bb=base64.b64decode(b''.join(get('b310b28353e8511eb66bd27d9b50f6d67e5e9496','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Actual-Stages5-6-True-Rank-And-Augmented-Owner-Polynomial-Source-With-Exact-Independent-K-Parents-And-Alpha-Clean-All-Type-Audits-Dec28.tar.xz.b64').split()),validate=True)
assert len(bb)==6600 and H(bb)=='877ebb9748612501c5c1624e35741a4c224648b54ffe7ee987978e7e77ab5e0f'
src=unpack(bb);assert len(src)-1==7
for n,b in src.items():
 if n=='SHA256SUMS':continue
 dest=cap/n;assert not dest.exists();dest.write_bytes(b)
# Consume exactly two already accepted generic U2 raw modules, neither
# recompiled; their verified standard imports are inside the original 3698.
for n,pin in json.loads(src['ORIGINAL-TWO-ACCEPTED-JOINT-LINEAR-ALGEBRA-RAW-RECEIPT.json']).items():
 if not isinstance(pin,dict):continue
 path='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/'+pin['path']
 b=base64.b64decode(b''.join(get(pin['git'],path).split()),validate=True)
 assert len(b)==pin['archive_bytes'] and H(b)==pin['archive_sha']
 fs=unpack(b);assert len(fs)-1==pin['archive_members_sha']
 raw=fs[pin['member']];assert len(raw)==pin['raw_bytes'] and H(raw)==pin['raw_sha']
 (w/'results'/(n+'.olean')).write_bytes(raw)
 print('REUSED_U2_INDEPENDENT_K_GENERIC',n,pin['raw_sha'],flush=True)
# Stage7 exact source and fixed standard facet additions.
ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
b=base64.b64decode(b''.join(get('8792f3bee7f2513b90fe872e227c73b3cdd9dfd0',ROOT+'U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Actual-Stage7-Only-Genuine-Free-Graph-Continuous-Compact-All-Direction-With-Already-K-Shared-R18-Raw-And-256-Standard-Pins-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==91288 and H(b)=='093eb55dcd5cf1578cedd2fa694c3c415835d8a021aa9d403011467277634bfd'
fs=unpack(b);assert len(fs)-1==8
for name,data in fs.items():
 if name=='SHA256SUMS':continue
 z=cap/name;assert not z.exists();z.write_bytes(data)
r18=json.loads((cap/'STAGE7-REAL-OLD-GENERIC-COMPACT-AND-CONTINUITY-FOUR-EXACT-K-RAW-PROVENANCE.json').read_text())
prefix=ROOT.removesuffix('CI-REMOTE/')
a=r18['R18_actual_parent_archive']
b=base64.b64decode(b''.join(get(a['git'],prefix+a['path']).split()),validate=True)
assert len(b)==a['bytes'] and H(b)==a['sha256']
fs=unpack(b);assert len(fs)-1==a['members_sha']
for n,sha in r18['R18_exact_needed_members'].items():
 raw=fs[n];assert H(raw)==sha
 p=w/'results'/pathlib.PurePosixPath(n).name;assert not p.exists();p.write_bytes(raw)
 print('REUSED_ACTUAL_R18_COMPACT_GENERIC',p.name,sha,flush=True)
a=r18['old_compact_parent_archive'];b=get(a['git'],prefix+a['path'])
assert len(b)==a['bytes'] and H(b)==a['sha256'];fs=unpack(b)
raw=fs[a['member']];assert len(raw)==a['raw_bytes'] and H(raw)==a['raw_sha']
p=w/'results'/pathlib.PurePosixPath(a['member']).name;assert not p.exists();p.write_bytes(raw)
# Stage8 source and exact pinned 465 extra standard modules; reuse exact
# accepted original R19 shared proof as a donor, not direct duplicate import.
b=base64.b64decode(b''.join(get('632d6bddefbf7a987f6d61c22598f807aa6b34c8',ROOT+'U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Actual-Stage8-One-Regular-Original-Raw-With-Same-Physical-Graph-Exact-R19-Selected-Proof-Donors-And-465-Standard-Pins-Alpha-Audit-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==150600 and H(b)=='c8be55c5207e060f801365ea7e6a064a2b2fba26b312ebc92fb00da66112baf6'
fs=unpack(b);assert len(fs)-1==13
for name,data in fs.items():
 if name=='SHA256SUMS':continue
 z=cap/name;assert not z.exists();z.write_bytes(data)
pinned=json.loads((cap/'STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json').read_text())
donor=cap/'spectral-donor';donor.mkdir()
a=pinned['R19_actual_shared_principal']
b=base64.b64decode(b''.join(get(a['git'],prefix+a['path']).split()),validate=True)
assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256'];fs=unpack(b);assert len(fs)-1==a['archive_members_sha']
raw=fs[a['member']];assert H(raw)==a['raw_sha']
(donor/pathlib.PurePosixPath(a['member']).name).write_bytes(raw)
# The previously checked same-line theorem is orthogonal: ordinary import.
a=pinned['R16_actual_same_complex_line']
b=base64.b64decode(b''.join(get(a['git'],prefix+a['path']).split()),validate=True)
assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256'];fs=unpack(b);assert len(fs)-1==a['archive_members_sha']
raw=fs[a['member']];assert H(raw)==a['raw_sha'];(w/'results'/pathlib.PurePosixPath(a['member']).name).write_bytes(raw)
six=json.loads((cap/'ORIGINAL-SIX-SPECTRAL-TRANSPORT.json').read_text());bb=b''
for n,sz,h in six['parts']:
 b=get(pinned['old_six_spectral_transport_git'],ROOT+n);assert len(b)==sz and H(b)==h;bb+=b
assert len(bb)==six['bytes'] and H(bb)==six['sha256'];fs=unpack(bb)
for stem,n,sz,h,*_ in six['member_evidence']:
 b=fs[n];assert len(b)==sz and H(b)==h
 p=donor/(stem+'.olean');assert not p.exists();p.write_bytes(b)
# Exact old44 are read only for original declaration comparisons. Previous
# selected138 proof is a physical parent and is not replayed once again.
p=index['pack'];bb=b''
for i,part in enumerate(p['parts']):
 assert i==part['i'];b=base64.b64decode(b''.join(get(part['commit'],part['path']).split()),validate=True)
 assert len(b)==part['n'] and H(b)==part['sha256'],i;bb+=b
assert len(bb)==p['bytes'] and H(bb)==p['sha256']
old44=unpack(bb);assert len(old44)-1==p['members_sha_verified']
provenance=json.loads(old44['ORIGINAL-DONOR-PROVENANCE.json']);assert len(provenance['raw_members'])==44
for n,a in provenance['raw_members'].items():
 b=old44[n];assert len(b)==a['bytes'] and H(b)==a['raw_SHA256']
 z=donor/pathlib.PurePosixPath(n).name
 if z.exists(): assert z.read_bytes()==b
 else: z.write_bytes(b)
assert len(list(donor.glob('*.olean')))==51
print('EXACT_SPECTRAL_DONORS',51,'OLD_SELECTED138_NOT_REPLAYED',flush=True)
# Restore the accepted *exact* selected original R19 spectral module
# published as parts by the earlier runner, no kernel replay now.
spec={"name":"H3-Actual-Selected-Original-R19-Spectral-Free-PZero-Exact-Kernel-On-Accepted-Preland-Dec28.tar.xz","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161689567881-H3-Actual-Selected-Original-R19-Spectral-Free-PZero-Exact-Kernel-On-Accepted-Preland-Dec28.tar.xz.b64.txt","bytes":286988,"sha256":"332eadfb33def322c803addb844d841d2c5de03a1677a6b34b89278443312695","members":17,"raw_sha256":"bd34857a9798c7737107a69e9f83745efb140aad8c340820de9332fd3efb8c25","parts":[{"commit":"78f4a47a3c57134be81f6fd0073caa225653c07f","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161689567881-H3-Actual-Selected-Original-R19-Spectral-Free-PZero-Exact-Kernel-On-Accepted-Preland-Dec28.tar.xz.b64.txt","bytes":286988,"sha256":"332eadfb33def322c803addb844d841d2c5de03a1677a6b34b89278443312695"}]}
bb=b''
for part in spec['parts']:
 b=base64.b64decode(b''.join(get(part['commit'],part['path']).split()),validate=True)
 assert len(b)==part['bytes'] and H(b)==part['sha256'];bb+=b
assert len(bb)==spec['bytes'] and H(bb)==spec['sha256']
a=unpack(bb);assert len(a)-1==spec['members']
stem='SelectedActualFreeNativeRegularOriginalSpectralRootsOnCheckedPrelandDec28';raw=a[stem+'.olean']
assert H(raw)==spec['raw_sha256']
assert b'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ' in a['SPEC-KERNEL-REPLAY.log'] and b'Exit status: 0' in a['SPEC-SELECTED-INDEPENDENT-K.log']
aud=json.loads(a['SPEC-SELECTED-TYPES-AXIOMS.json']);assert aud['exact_types']==4 and len(aud['axioms'])==4 and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in aud['axioms'].values())
(w/'results'/(stem+'.olean')).write_bytes(raw)
prev=(cap/'old-selected-138-exact-names.txt').read_text().splitlines()+[x.split('\t',1)[1] for x in a[stem+'.olean.selected.tsv'].decode().splitlines()]
(cap/'all-previous-actual-original-selected-names.txt').write_text('\n'.join(sorted(set(prev)))+'\n')
(w/'results'/'REUSED-ACTUAL-SPECTRAL-SELECTED-RECEIPT.json').write_text(json.dumps({'raw_sha256':H(raw),'archive':spec,'types_axioms':aud,'replayed_again':False},indent=2)+'\n')
# Exact new physical stage9–11 sources plus standard closure increment.
b=base64.b64decode(b''.join(get('3e0b4cef12520956656fa4105e7da9839acb31d2',ROOT+'U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Actual-Reverse-Rank-Stage9-And-Exact-Original-Full-R-Marked-Physical-Stage10-11-WIP-Selected-Kernel-Audits-And-22-Standard-Pins-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==38456 and H(b)=='cb3c231776a5740b04d2930d319d979518f92fc972937b9eca827550d109d4b6'
fs=unpack(b);assert len(fs)-1==17
for n,data in fs.items():
 if n=='SHA256SUMS':continue
 p=cap/n;assert not p.exists();p.write_bytes(data)
# Read only original physical donors. Never import their huge closure at
# once into the free environment. Existing same-name actual raw must match.
b=get('267b4823b989650a2416b648cf5c5c013ab0f1c1','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/PHYSICAL-ORIGINAL-FIFTY-THREE-RAW-EXTERNAL-LOCATORS-ALL-EXACT-SHA-AND-42-SHARD-TRANSPORT.json')
assert len(b)==35396 and H(b)=='8bd5eec03de3dd553d9099c71a64f0f534a8e45d9fa70163c4f76a86ec46393a'
(cap/'PHYSICAL-ORIGINAL-FIFTY-THREE-RAW-EXTERNAL-LOCATORS-ALL-EXACT-SHA-AND-42-SHARD-TRANSPORT.json').write_bytes(b)
plan=json.loads(b)
def keep_raw(stem,raw,sha,sz):
 assert len(raw)==sz and H(raw)==sha,stem
 p=donor/(stem+'.olean')
 if p.exists(): assert p.read_bytes()==raw,stem
 else:p.write_bytes(raw)
for a in plan['single_original_packs']:
 b=get(a['git'],prefix+a['path']);assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256']
 fs=unpack(b);assert len(fs)-1==a['archive_members_sha']
 for stem,v in a['keep'].items(): keep_raw(stem,fs[v['member']],v['sha256'],v['bytes'])
 print('PHYSICAL_OLD_EXACT_ARCHIVE',a['kind'],len(a['keep']),flush=True)
# Sparse 42 old donor transport, each piece verified prior to aggregation.
# Parallel read max six, no unbounded fetch and no recompilation.
from concurrent.futures import ThreadPoolExecutor
sp=plan['sparse42']
def one(part):
 n,sz,sha=part;b=get(sp['git'],prefix+sp['path_prefix']+n)
 assert len(b)==sz and H(b)==sha,n
 return b
with ThreadPoolExecutor(max_workers=6) as ex:bb=b''.join(ex.map(one,sp['parts']))
assert len(bb)==sp['bytes'] and H(bb)==sp['sha256'];fs=unpack(bb);assert len(fs)-1==43
for stem,n,sz,sha,*_ in sp['member_evidence']:keep_raw(stem,fs[n],sha,sz)
print('EXACT_OLD_PHYSICAL_DONORS',len(list(donor.glob('*.olean'))),flush=True)
# WIP preflight: exact label count is r with no hidden padding.
b=base64.b64decode(b''.join(get('1fb56c460273011e38c55a9c45a517e06fe1cfe4','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Stage10-Original-Critical-R-Label-Count-Explicit-Linear-Normalization-Source-WIP-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==4692 and H(b)=='58b4d826ef0bae48a282691c1b62d13d7b918b5898fe49e4f76adaa3a70ce846'
fs=unpack(b);assert len(fs)-1==2
r=json.loads(fs['STAGE10-ORIGINAL-CARDINALITY-PREFLIGHT-SAME-EXACT-TYPE.json'])
name='OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.lean'
assert H((cap/name).read_bytes())==r['old_source_sha256'] and H(fs[name])==r['new_source_sha256']
(cap/name).write_bytes(fs[name])
(w/'results'/'STAGE10-ORIGINAL-CARDINALITY-PREFLIGHT-SAME-EXACT-TYPE.json').write_bytes(fs['STAGE10-ORIGINAL-CARDINALITY-PREFLIGHT-SAME-EXACT-TYPE.json'])
# Exact original selected physical label and axis alias Fintype instances.
b=base64.b64decode(b''.join(get('ff3c2bb745c51fda8405312970e73e39207cd330','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Stage10-Selected-Original-Labels-And-Axes-Exact-Finite-Sum-Instances-Source-WIP-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==5400 and H(b)=='f35f668eea13febd631e164f3c31dc0a9b1fb2e7f02c18d4e6296a1e66658599'
fs=unpack(b);assert len(fs)-1==4
r=json.loads(fs['STAGE10-SELECTED-ORIGINAL-LABEL-AND-AXIS-FINTYPE-PREFLIGHT.json'])
stem='OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2'
assert H((cap/(stem+'.lean')).read_bytes())==r['previous_source_sha256'] and H((cap/(stem+'.audit.lean')).read_bytes())==r['previous_audit_sha256']
for ext in ('.lean','.audit.lean','.types-axioms-names.json'):(cap/(stem+ext)).write_bytes(fs[stem+ext])
(w/'results'/'STAGE10-SELECTED-ORIGINAL-LABEL-AND-AXIS-FINTYPE-PREFLIGHT.json').write_bytes(fs['STAGE10-SELECTED-ORIGINAL-LABEL-AND-AXIS-FINTYPE-PREFLIGHT.json'])

# Make the previously prepared type-elaboration disambiguations and only the two observed v78 original Stage9 normalization repairs,
# all source-only and with pinned before/after hashes. No witness, premise,
# original type or previously accepted stage is changed.
extra=[{"name":"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.lean","old":"c5269da75597d35923a9bcafc670a5dbc648aba029b0134a99bda3c0cd78d6bd","new":"c06afdf30e794dac03c634a0d494803da9c607ef4f885b9f848e0ce39ba29f56","find":"Bank ℂ (3+(u+f)) (B+1)","replacement":"(Fin (B+1)→Fin (3+(u+f))→ℂ)","count":3,"reason":"literal original bank type under selected alias, no change to physical space"},{"name":"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.lean","old":"85359d9b875a03742d2d206b88922b761244e8f8255bfc1e9d7e3c882c1afcb5","new":"3d4554a0c4743508a6b9e3eb07654ceb75d03c51aa5a811cb8771d82e77c39e6","find":"finrank ℂ (⨆i:Fin m,K (.inr i))=m*d","replacement":"finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d","count":1,"reason":"explicit receiving submodule rank carrier, same original type"},{"name":"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.audit.lean","old":"0f0a315dbe220efc2d110e9947ed0d05dd534890c2ce400c329512e6d88d5ac8","new":"b8a4338387d44f79292fb60d209713059c502426cd8109f4e91f30de30330213","find":"finrank ℂ (⨆i:Fin m,K (.inr i))=m*d","replacement":"finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d","count":1,"reason":"explicit receiving submodule rank carrier, same original type"},{"name":"AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2.lean","old":"d976f76f85ed969c3a70ca7c12635d19b61edac860f67014e13e7c7109e7e5de","new":"65a5e76c80e44b9f596e6f1c08a8996d6f460a501d5213d254666dad0d8503b2","find":"  have Ginj:Function.Injective G.mulVec:=by\n    have cnt:=","replacement":"  have Ginj:Function.Injective G.mulVec:=by\n    change Function.Injective G.mulVecLin\n    have cnt:=","count":1,"reason":"explicit original mulVecLin coercion for ker_eq_bot; current U2 checked similar source needed this exact elaboration hint"},{"name":"AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2.lean","old":"65a5e76c80e44b9f596e6f1c08a8996d6f460a501d5213d254666dad0d8503b2","new":"438899dd63e1bbb1feb79cab930c7c8205d0765afec35a8cb9d69ae0583aec0d","find":"    rw [rg,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at cnt","replacement":"    rw [rg,Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at cnt\n    simp only [Fintype.card_fin] at cnt","count":1,"reason":"actual v78 job161696540994 error 136:47, second Fin cardinal left by rw; normalize both actual Fin.card terms"},{"name":"AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2.lean","old":"438899dd63e1bbb1feb79cab930c7c8205d0765afec35a8cb9d69ae0583aec0d","new":"9dd8c09dfac101c28ea42a6c35a7543532d4778ef380e9fdf0312b02cf85f8aa","find":"      rw [←ht i,ti,map_zero]\n    have bound:=hall R nz","replacement":"      rw [←ht i,ti,map_zero] <;> rfl\n    have bound:=hall R nz","count":1,"reason":"actual v78 job161696540994 error159:17, only zero=zero applied i remains after map_zero; definitional rfl"},{"name":"AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2.lean","old":"9dd8c09dfac101c28ea42a6c35a7543532d4778ef380e9fdf0312b02cf85f8aa","new":"441b6a1584079a3b7a54c36c587d473c39633487d8ace2903487a79210747b4d","find":"      rw [←ht i,ti,map_zero] <;> rfl","replacement":"      rw [←ht i,ti,map_zero]\n      rfl","count":1,"reason":"actual v79 job161702568487 sole error 165:29 unnecessarySeqFocus; normal sequential rw then rfl, no linter suppression, no mathematical change"}]
for patch in extra:
 dest=cap/patch['name']; old=dest.read_bytes();assert H(old)==patch['old'],patch['name']
 a=old.decode('utf-8');assert a.count(patch['find'])==patch['count']
 new=a.replace(patch['find'],patch['replacement']).encode()
 assert H(new)==patch['new'],patch['name'];dest.write_bytes(new)
(w/'results'/'STAGE10-11-EXACT-ORIGINAL-BANK-AND-RANK-CARRIER-PREFLIGHT.json').write_text(json.dumps(extra,indent=2)+'\n')

# Correct only known separate type-audit let indentation; proof source
# and exact type binders unchanged, verify original and corrected bytes.
b=base64.b64decode(b''.join(get('a6a2f167e397891d09cd489c5b9e0c301d8984af','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Stage7-And-9-Only-Separate-Type-Audit-Explicit-Let-Delimiter-Patch-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==2412 and H(b)=='7598ce8924cea09962a0ff88f8cd181dcd7f4e1ae5a92baecad92389241d33ed'
fs=unpack(b);assert len(fs)-1==3
receipt=json.loads(fs['FUTURE-ONLY-TYPE-AUDIT-LET-DELIMITERS-ORIGINAL-MATHEMATICAL-SOURCES-UNCHANGED.json'])
name='AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2.audit.lean'
assert H((cap/name).read_bytes())==receipt[name]['original_audit_sha'] and H(fs[name])==receipt[name]['updated_audit_sha']
(cap/name).write_bytes(fs[name])
(w/'results'/'SEPARATE-TYPE-AUDIT-DELIMITER-ONLY-RECEIPT.json').write_text(json.dumps(receipt[name],indent=2)+'\n')
# Both stage9 and the original physical selected block are already actually
# independently verified. Recover their exact immutable raw objects, with
# no new generator replay and no Lean compile for stage9/selected.
oldPhys={"commit":"c19cfb366e59590df557df85756de20112131c7a","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161709628791-H3-Actual-Selected-Original-Free-PZero-AllR-Physical-Owner-And-Forward-Read-Exact-Kernel-Dec28.tar.xz.b64.txt","bytes":445124,"sha256":"ba314cb916fbe8ef59bf08bbd526d0b2b20d34200796796c212ea954a46c45a5","members":17,"raw_sha256":"ff972c5e0195c4f68931353fb6bb991d20f3a8fab017f4c92e36c6914dcc7591"}
b=base64.b64decode(b''.join(get(oldPhys['commit'],oldPhys['path']).split()),validate=True)
assert len(b)==oldPhys['bytes'] and H(b)==oldPhys['sha256']
old=unpack(b);assert len(old)-1==oldPhys['members']
physStem='SelectedActualFreeNativeAllRPhysicalOwnerAndForwardReadRootsOnCheckedOriginalRegularRawDec28'
raw=old[physStem+'.olean'];assert H(raw)==oldPhys['raw_sha256']
assert b'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE 53' in old['PHYS-KERNEL-REPLAY.log'] and b'Exit status: 0' in old['PHYS-SELECTED-INDEPENDENT-K.log']
audit=json.loads(old['PHYS-SELECTED-TYPES-AXIOMS.json']);assert audit['exact_original_constantinfo_comparisons']==18 and len(audit['axioms'])==18 and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in audit['axioms'].values())
(w/'results'/(physStem+'.olean')).write_bytes(raw)
(w/'results'/'REUSED-ACTUAL-PHYSICAL-53-SELECTED-RECEIPT.json').write_text(json.dumps({'archive':oldPhys,'type_axioms':audit,'replayed_again':False},indent=2)+'\n')
print('REUSED_ORIGINAL_PHYSICAL_SELECTED_53_RAW',H(raw),'NO_REPLAY',flush=True)
# v80 Stage10 first actual strict: map_smul branch RHS under a lambda
# failed definitional rewriting, and four known actual original names
# were treated as autoImplicit binders. Expose scalar coordinate equality;
# fully qualify the same fixed original constants, prohibit accidental
# implicit names, retain identical original theorem type and actual data.
stage10patches=[
 ("OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.lean",'c06afdf30e794dac03c634a0d494803da9c607ef4f885b9f848e0ce39ba29f56','aee279eeb332fb27597cb1ff0227d59638ddfea307302d38368cb664c45bef8c',"import AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2\nimport SelectedActualFreeNativeAllRPhysicalOwnerAndForwardReadRootsOnCheckedOriginalRegularRawDec28\n\nnamespace RectangularH3.Gale.Actual6110\nopen Matrix MvPolynomial Module LinearMap Submodule RawArbitraryFieldDimensionDec26\nopen scoped BigOperators Classical\nset_option autoImplicit false\nnoncomputable section\n\n/-- The selected old source aliases retain their exact original finite\nlabel and axis sets. Explicit original-sum typeclass instances mirror\nthe already checked 1314 row/output instances, without increasing marks. -/\ninstance nativeFreeOriginalPartialLabelsFintypeDec28 {b f u:ℕ} :\n    Fintype (M2PartialLabels6592135 b f u) := by\n  change Fintype (Fin b⊕((Fin f×Fin (b-1))⊕Fin u))\n  infer_instance\n\ninstance nativeFreeOriginalTrueAxisFintypeDec28 {u:ℕ} :\n    Fintype (M2TrueAxis6592135 u) := by\n  change Fintype (Fin 3⊕Fin u)\n  infer_instance\n\n/-- Full-width physical mark roster uses exactly the original r marks:\nb originals + all (u+f)B eigenmarks + the u genuine anchor marks. -/\ntheorem nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28\n    {B u f E r:ℕ}(he:E=2*(B+1)+f)(size:r+E=(3+(u+f))*(B+1)):\n    Fintype.card (M2PartialLabels6592135 (B+1) (u+f) u)=r:=by\n  change Fintype.card (Fin (B+1) ⊕ ((Fin (u+f)×Fin B) ⊕ Fin u))=r\n  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]\n  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at size he ⊢\n  omega\n\n/-- Re-index the old product-valued full physical read into the original\nsum-coordinate graph without dropping a single free-row scalar. -/\ndef nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28\n    {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f):\n    ((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ)→ₗ[ℂ](Fin E→ℂ) where\n  toFun:=fun z j=>match ord j with\n    | .inl k=>z.1.1 k\n    | .inr (.inl k)=>z.1.2 k\n    | .inr (.inr l)=>z.2 l\n  map_add':=by intro x y;funext j;rcases ord j with k|k|l <;> rfl\n  map_smul':=by\n    intro a x\n    funext j\n    change (match ord j with\n      | .inl k=>(a • x).1.1 k\n      | .inr (.inl k)=>(a • x).1.2 k\n      | .inr (.inr l)=>(a • x).2 l) =\n      a • (match ord j with\n      | .inl k=>x.1.1 k\n      | .inr (.inl k)=>x.1.2 k\n      | .inr (.inr l)=>x.2 l)\n    rcases ord j with k|k|l\n    · rfl\n    · rfl\n    · rfl\n\n/-- Each original output coordinate is read at its true inverse index.\nExplicit typed congruence avoids definally opaque selected-alias rewriting. -/\ntheorem nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28\n    {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\n    (q:Real6110Outputs1606 (B+1) f):\n    nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z (ord.symm q)=\n      (match q with\n       | .inl j=>z.1.1 j\n       | .inr (.inl j)=>z.1.2 j\n       | .inr (.inr l)=>z.2 l):=by\n  exact congrArg (fun k:Real6110Outputs1606 (B+1) f=>match k with\n       | .inl j=>z.1.1 j\n       | .inr (.inl j)=>z.1.2 j\n       | .inr (.inr l)=>z.2 l) (ord.apply_symm_apply q)\n\ntheorem nativeFreeOriginalPhysicalProductReadNoLossDec28\n    {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\n    (zero:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z=0):z=0:=by\n  have qzero(q:Real6110Outputs1606 (B+1) f):nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z (ord.symm q)=0:=congrFun zero _\n  have all(q:Real6110Outputs1606 (B+1) f):\n      (match q with | .inl j=>z.1.1 j | .inr (.inl j)=>z.1.2 j | .inr (.inr l)=>z.2 l)=0:=\n    (nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 ord z q).symm.trans (qzero q)\n  apply Prod.ext\n  · apply Prod.ext\n    · funext j\n      exact all (.inl j)\n    · funext j\n      exact all (.inr (.inl j))\n  · funext l\n    exact all (.inr (.inr l))\n\n/-- Actual full-width free and anchored chart at its own true regular raw\nL. The original nodal all-r kernel and every selected owner are sent by\nONE common physical read to exactly their real full-f graph and cut.\nReverse onto-ness is the existing accepted dimension theorem on the\noriginal marks, not an independently manufactured form. -/\ntheorem nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\n    {B u f E d r m:ℕ}(dim:B=d+u)(b2:2≤B+1)\n    (he:E=2*(B+1)+f)(size:r+E=(3+(u+f))*(B+1))\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (v:Fin (B+1)→ℂ)(hv:Function.Injective v)\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\n    (geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (ker (u2OriginalSumCovector1254 ℂ B)))\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\n       u2OriginalSumCovector1254 ℂ B Y=1)\n    (good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw):\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\n       _root_.Module.finrank ℂ (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)=E ∧\n       ∃iso:(RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)≃ₗ[ℂ](Fin E→ℂ),\n         ∀i,((RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i)).comap (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y).subtype).map iso.toLinearMap=\n            nativeFreeActualCutPolarDec28 ord v raw (lab i):=by\n  classical\n  choose θ bas Y eig anc norm using geo\n  let rel:Fin u⊕Fin f≃Fin (u+f):=finSumFinEquiv\n  let sel:Fin u↪Fin (u+f):=⟨fun l=>rel (.inl l),fun _ _ h=>Sum.inl.inj (rel.injective h)⟩\n  let free(l:Fin f):=rel (.inr l)\n  have cover(t:Fin (u+f)):(∃i,sel i=t)∨(∃l,free l=t):=by\n    cases eq:rel.symm t with\n    | inl i=>exact .inl ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\n    | inr i=>exact .inr ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\n  let S:=M2PartialLabels6592135 (B+1) (u+f) u\n  let axis:M2TrueAxis6592135 (u+f)≃Fin (3+(u+f)):=finSumFinEquiv\n  let idx:S≃Fin r:=Fintype.equivOfCardEq ((nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28 (B:=B) (u:=u) (f:=f) he size).trans (Fintype.card_fin r).symm)\n  let pos:(Fin (m+1)⊕Fin m)↪Fin r:=⟨fun i=>idx (.inl (lab i)),fun _ _ h=>lab.injective (Sum.inl.inj (idx.injective h))⟩\n  let L(t:Fin (u+f)):=u2EntireOriginalL1342 raw (rel.symm t)\n  let scale(t:Fin (u+f)):=θ (rel.symm t)\n  let basis(t:Fin (u+f)):=bas (rel.symm t)\n  let g:Fin (B+1)→ℂ:=Pi.single 0 1\n  let β:=u2OriginalSumCovector1254 ℂ B\n  have βi(i:Fin (B+1)):β (Pi.single i 1)=1:=by\n    change (∑j,(Pi.single i 1:Fin (B+1)→ℂ) j)=1\n    simp [Pi.single_apply]\n  have srel(l:Fin u):rel.symm (sel l)=Sum.inl l:=rel.symm_apply_apply (.inl l)\n  let YY(l:Fin u):=Y (.inl l)\n  have eigA(t:Fin (u+f))(l:Fin B):L t ((basis t l).val)=scale t l • ((basis t l).val):=eig _ _\n  have ancA(l:Fin u):YY l-L (sel l) (YY l)=g:=by simpa only [YY,L,srel,g] using anc (.inl l)\n  let px:=m2PartialXLarge6592135 sel (fun j=>v j^2) v scale\n  let py:=m2PartialYLarge6592135 (b:=B+1) (f:=u+f) (u:=u) (fun t l=>(basis t l).val) YY\n  let x(t:Fin r)(j:Fin (3+(u+f))):=px (idx.symm t) (axis.symm j)\n  let y(t:Fin r):=py (idx.symm t)\n  let take:(Fin (B+1)→Fin (3+(u+f))→ℂ)→ₗ[ℂ](Fin (B+1)→M2TrueAxis6592135 (u+f)→ℂ):=\n    {toFun:=fun F j t=>F j (axis t),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}\n  let read:=m2LargeCommonRead6592135 free L g\n  let num:=nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord\n  let real:=num.comp (read.comp take)\n  let K(i:Fin (m+1)⊕Fin m):=nativeFreeActualCutPolarDec28 ord v raw (lab i)\n  obtain ⟨dims,top,_,_,_⟩:=nativeFreeGoodRawRecoversEveryGenuineCutAndSenderReceiverFourteenDec28 dim ord v lab raw good\n  have spans:(⨆i,K i)=⊤:=by\n    apply top_unique\n    change Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))=⊤ at top\n    rw [←top]\n    apply Finset.sup_le\n    intro i _\n    exact le_iSup K (.inl i)\n  have toAnn(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i)):Nodal.Ann px py (.inl (lab i)) (take F):=by\n    have radial:RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks x y F=0:=mem.1\n    have lft:(LinearMap.pi (fun j=>RectangularH3.Gale.RawArbitraryFieldDimensionDec26.leftAt (x (pos i)) j)) F=0:=mem.2.1\n    have rgt:(LinearMap.pi (fun a=>RectangularH3.Gale.RawArbitraryFieldDimensionDec26.rightAt (y (pos i)) a)) F=0:=mem.2.2\n    have reindex(t:S)(j:Fin (B+1)):\n        (∑l:Fin (3+(u+f)),x (idx t) l*F j l)=(∑a,px t a*(take F) j a):=by\n      rw [←axis.sum_comp (fun l:Fin (3+(u+f))=>x (idx t) l*F j l)]\n      simp only [x,Equiv.symm_apply_apply,take,LinearMap.coe_mk,AddHom.coe_mk]\n    refine ⟨?_,?_,?_⟩\n    · intro q\n      have hh:=congrFun radial (idx q)\n      simpa only [RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks,LinearMap.pi_apply,RectangularH3.Gale.RawArbitraryFieldDimensionDec26.point_apply,y,Equiv.symm_apply_apply,Pi.zero_apply,reindex] using hh\n    · intro a\n      have hh:=congrFun rgt (axis a)\n      simp only [LinearMap.pi_apply,RectangularH3.Gale.RawArbitraryFieldDimensionDec26.right_apply,Pi.zero_apply] at hh\n      change (∑j,py (idx.symm (idx (.inl (lab i)))) j*F j (axis a))=0 at hh\n      rw [Equiv.symm_apply_apply] at hh\n      exact hh\n    · intro j\n      have hh:=congrFun lft j\n      simp only [LinearMap.pi_apply,RectangularH3.Gale.RawArbitraryFieldDimensionDec26.left_apply,Pi.zero_apply] at hh\n      change (∑l,x (idx (.inl (lab i))) l*F j l)=0 at hh\n      exact (reindex _ j).symm.trans hh\n  have pair(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i)):real F∈K i ∧ (real F=0→F=0):=by\n    let H:=take F\n    let phys:=read H\n    have rd:=m2_large_ann_joint_recovery6592135 sel free cover v (fun j=>v j^2) hv scale β basis L g\n        (βi 0) βi eigA YY ancA (fun l=>norm (.inl l)) (lab i) H (toAnn i F mem)\n    let R:trueRow1606 (K:=ℂ) (lab i):=⟨phys.1.1,LinearMap.mem_ker.mpr rd.1⟩\n    have sl(j:Fin (B+1)):phys.1.2 j= -(v (lab i)+v j)*R.val j:=by\n      change phys.1.2 j= -(v (lab i)+v j)*phys.1.1 j\n      rw [rd.2.1 j]\n      by_cases h:lab i=j\n      · subst j;rw [rd.1,mul_zero,mul_zero]\n      · have ne:v (lab i)-v j≠0:=sub_ne_zero.mpr (fun eq=>h (hv eq))\n        field_simp [ne]\n        ring\n    have usedA(l:Fin u)(j:Fin (B+1)):L (sel l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inl l) (lab i) j):=by\n      simpa only [L,srel] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inl l) (lab i) j\n    have usedF(l:Fin f)(j:Fin (B+1)):L (free l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inr l) (lab i) j):=by\n      simpa only [L,free,Equiv.symm_apply_apply] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inr l) (lab i) j\n    have freeRead(l:Fin f):phys.2 l=∑j,eval raw (u2RawCutVector1314 (.inr l) (lab i) j)*R.val j:=by\n      have hh:=rd.2.2.1 l\n      change phys.2 l=∑j,L (free l) (Pi.single (lab i) 1) j*R.val j at hh\n      simpa only [usedF] using hh\n    have anchor:R∈(nativeFreeActualAnchorRowsDec28 raw (lab i)).ker:=by\n      apply LinearMap.mem_ker.mpr;funext l\n      have hh:=rd.2.2.2.1 l\n      change (∑j,(g j+L (sel l) (Pi.single (lab i) 1) j)*R.val j)=0 at hh\n      change (∑j,(g j+eval raw (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j)=0\n      simpa only [usedA] using hh\n    let A:=nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) (lab i)\n    have eqReal:real F=A R:=by\n      funext j\n      obtain ⟨q,rfl⟩:=ord.symm.surjective j\n      have coords:=nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (lab i) R\n      have atq:=nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 ord phys q\n      rcases q with k|k|l\n      · exact atq.trans (coords.1 k).symm\n      · exact atq.trans ((sl k).trans (coords.2.1 k).symm)\n      · exact atq.trans ((freeRead l).trans (coords.2.2 l).symm)\n    constructor\n    · rw [eqReal]\n      exact ⟨R,anchor,rfl⟩\n    · intro zr\n      have zeroPhys:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord phys=0:=zr\n      have zeroH:=rd.2.2.2.2 (nativeFreeOriginalPhysicalProductReadNoLossDec28 ord phys zeroPhys)\n      funext j a\n      obtain ⟨k,rfl⟩:=axis.surjective a\n      exact congrFun (congrFun zeroH j) k\n  obtain ⟨amount,e,_,all⟩:=\n    u2_the_same_forward_read_on_the_actual_source_polar_of_each_selected_mark_recovers_the_whole_unaugmented_nodal_kernel_and_the_exact_individual_postcut_planes_without_a_reverse_constructor_dec27\n      (show 2≤3+(u+f) by omega) b2 size (show E=d+(3+(u+f)+(B+1)-2) by omega)\n      (show _root_.Module.finrank ℂ (Fin E→ℂ)=E by simp) x y pos real K dims spans\n      (fun i F h=>(pair i F h).1) (fun i F h=>(pair i F h).2)\n  exact ⟨x,y,pos,amount,e,all⟩\n\nend\nend RectangularH3.Gale.Actual6110\n"),
 ("OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.audit.lean",'6932456ebd2e1de654dc7e85f14e71e69d99494e8cbeb879d67cc6cfdc535fc5','161dd138c998b00b7d675a767a13cc73086e08638f5876bd25fc18d39a8016c9',"import OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2\nnamespace RectangularH3.Gale.Actual6110\nopen Matrix MvPolynomial Module LinearMap Submodule RawArbitraryFieldDimensionDec26\nopen scoped BigOperators Classical\nset_option autoImplicit false\nnoncomputable section\n#check (@nativeFreeOriginalPartialLabelsFintypeDec28 : ∀ {b f u:ℕ}, Fintype (M2PartialLabels6592135 b f u))\n#check (@nativeFreeOriginalTrueAxisFintypeDec28 : ∀ {u:ℕ}, Fintype (M2TrueAxis6592135 u))\n#print axioms nativeFreeOriginalPartialLabelsFintypeDec28\n#print axioms nativeFreeOriginalTrueAxisFintypeDec28\n#check (@nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28 : ∀ {B u f E r:ℕ}(_he:E=2*(B+1)+f)(_size:r+E=(3+(u+f))*(B+1)),\n    Fintype.card (M2PartialLabels6592135 (B+1) (u+f) u)=r)\n#check (@nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 : ∀ {B f E:ℕ}(_ord:Fin E≃Real6110Outputs1606 (B+1) f),\n    ((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ)→ₗ[ℂ](Fin E→ℂ))\n#check (@nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 : ∀ {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\n    (q:Real6110Outputs1606 (B+1) f),\n    nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z (ord.symm q)=\n      (match q with\n       | .inl j=>z.1.1 j\n       | .inr (.inl j)=>z.1.2 j\n       | .inr (.inr l)=>z.2 l))\n#check (@nativeFreeOriginalPhysicalProductReadNoLossDec28 : ∀ {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\n    (_zero:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z=0),z=0)\n#check (@nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28 : ∀ {B u f E d r m:ℕ}(_dim:B=d+u)(_b2:2≤B+1)\n    (_he:E=2*(B+1)+f)(_size:r+E=(3+(u+f))*(B+1))\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\n    (v:Fin (B+1)→ℂ)(_hv:Function.Injective v)\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\n    (_geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (ker (u2OriginalSumCovector1254 ℂ B)))\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\n       u2OriginalSumCovector1254 ℂ B Y=1)\n    (_good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw),\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\n       _root_.Module.finrank ℂ (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)=E ∧\n       ∃iso:(RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)≃ₗ[ℂ](Fin E→ℂ),\n         ∀i,((RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i)).comap (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y).subtype).map iso.toLinearMap=\n            nativeFreeActualCutPolarDec28 ord v raw (lab i))\n#print axioms nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28\n#print axioms nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28\n#print axioms nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28\n#print axioms nativeFreeOriginalPhysicalProductReadNoLossDec28\n#print axioms nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\nend\nend RectangularH3.Gale.Actual6110\n")
]
for name,oldHash,newHash,source in stage10patches:
 dest=cap/name
 assert H(dest.read_bytes())==oldHash and H(source.encode())==newHash
 dest.write_text(source)
(w/'results'/'STAGE10-R2-V80-OBSERVED-COORDINATE-SMUL-AND-EXACT-NAMES-ONLY.json').write_text(json.dumps({'previous_job':161709628791,'patches':[{'file':n,'old':h,'new':k}for n,h,k,_ in stage10patches],'actual_diagnostic':'map_smul explicit same ord j on both sides, actual Basis/finrank/full/both names qualified in source and audit, no implicit unknown identifiers; no new hypotheses or changed types'},indent=2)+'\n')

# Stage101 original raw passed strict and independent K, and all ten
# named type/axiom checks, but the three additional frontend probes
# failed on selected Bank coercions. Preserve the actual returned
# candidate exactly. No recompile or K repeat for it. The same ten
# named type checks are independently run, and a new literal Pi
# adapter checks all five exact raw objects (rfl), original physical
# equations and the three previously unelaborated operations.
candidate=base64.b64decode(b''.join(get('38978d42faafaadbcf2929a700e89b70f5ce1531',"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161739447342-H3-UNACCEPTED-CANDIDATE-Actual-Free-Native-Original-Physical-Stage-101-Strict-Pending-TYPE-AXIOMS-Dec28.tar.xz.b64.txt").split()),validate=True)
assert len(candidate)==53284 and H(candidate)=="77ce480fd5480e41780a27f81744cd41d08dd97f10b0016905a6855e1638bdee"
fs=unpack(candidate);assert len(fs)-1==10
pre="ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28"
assert H(fs[pre+'.olean'])=="cd311768411d89bcdd66d6b760b11b7c37e4a48a14389e6eda5cbeee17d17242" and len(fs[pre+'.olean'])==202280
assert H(fs[pre+'.lean'])=="dd0e3f5b61cf86c00bf85e21c061a2959241a844b4db6c8ad76c8693af937ac1" and H(fs[pre+'.audit.lean'])=="4f6bdbdb6679aa6afb0e4dddde16e3c4a717f300b5058f8bf166bec56487f20c"
assert b'Exit status: 0' in fs[pre+'-STRICT.log'] and b'Exit status: 0' in fs[pre+'-INDEPENDENT-K.log']
assert b'Exit status: 1' in fs[pre+'-TYPE-AXIOMS.log'] and b'UNACCEPTED' in fs['UNACCEPTED-CANDIDATE-STATUS.txt']
(cap/(pre+'.lean')).write_bytes(fs[pre+'.lean'])
(w/'results'/(pre+'.olean')).write_bytes(fs[pre+'.olean'])
for n in [pre+'-STRICT.log',pre+'-INDEPENDENT-K.log']:
 (w/'results'/n).write_bytes(fs[n])
(w/'results'/(pre+'.original-v84-failed-audit.lean')).write_bytes(fs[pre+'.audit.lean'])
(w/'results'/(pre+'-ORIGINAL-V84-FAILED-PROBES.log')).write_bytes(fs[pre+'-TYPE-AXIOMS.log'])
(w/'results'/'ORIGINAL-V84-CANDIDATE-STATUS.txt').write_bytes(fs['UNACCEPTED-CANDIDATE-STATUS.txt'])
(w/'results'/'ORIGINAL-V84-CANDIDATE-SHA256SUMS.txt').write_bytes(fs['SHA256SUMS'])
(w/'results'/'ORIGINAL-V84-CANDIDATE-CAPSULE-PIN.txt').write_bytes(fs['CAPSULE-PIN.txt'])
r5_patches=json.loads("[{\"name\":\"ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28.named-audit.lean\",\"original\":null,\"sha\":\"1fc0b1ecb886fe5254d819b885ae762a21a5b807870b628732606fe4bb04e8e2\",\"bytes\":3136,\"content\":\"import ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@nativeFreeOriginalNodalBankCarrierIsLiterallyTheOldPiTypeDec28 : ∀ a b:ℕ, RectangularH3.Gale.RawArbitraryFieldDimensionDec26.Bank ℂ a b=(Fin b→Fin a→ℂ))\\n#check (@nativeFreeOriginalNodalBankAddCommMonoidDec28 : ∀ {a b:ℕ}, AddCommMonoid (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.Bank ℂ a b))\\n#check (@nativeFreeOriginalNodalBankAddCommGroupDec28 : ∀ {a b:ℕ}, AddCommGroup (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.Bank ℂ a b))\\n#check (@nativeFreeOriginalNodalBankComplexModuleDec28 : ∀ {a b:ℕ}, _root_.Module ℂ (RectangularH3.Gale.RawArbitraryFieldDimensionDec26.Bank ℂ a b))\\n#print axioms nativeFreeOriginalNodalBankCarrierIsLiterallyTheOldPiTypeDec28\\n#print axioms nativeFreeOriginalNodalBankAddCommMonoidDec28\\n#print axioms nativeFreeOriginalNodalBankAddCommGroupDec28\\n#print axioms nativeFreeOriginalNodalBankComplexModuleDec28\\n\\n-- Three literal carrier probes from the original audit remain recorded\\n-- as failed in the immutable candidate archive. Their equivalent\\n-- exact original Pi-ascribed checks occur in the new adapter audit.\\n#check (@nativeFreeOriginalPartialLabelsFintypeDec28 : ∀ {b f u:ℕ}, Fintype (M2PartialLabels6592135 b f u))\\n#check (@nativeFreeOriginalTrueAxisFintypeDec28 : ∀ {u:ℕ}, Fintype (M2TrueAxis6592135 u))\\n#print axioms nativeFreeOriginalPartialLabelsFintypeDec28\\n#print axioms nativeFreeOriginalTrueAxisFintypeDec28\\n#check (@nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28 : ∀ {B u f E r:ℕ}(_he:E=2*(B+1)+f)(_size:r+E=(3+(u+f))*(B+1)),\\n    Fintype.card (M2PartialLabels6592135 (B+1) (u+f) u)=r)\\n#check (@nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 : ∀ {B f E:ℕ}(_ord:Fin E≃Real6110Outputs1606 (B+1) f),\\n    ((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ)→ₗ[ℂ](Fin E→ℂ))\\n#check (@nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 : ∀ {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\\n    (q:Real6110Outputs1606 (B+1) f),\\n    nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z (ord.symm q)=\\n      (match q with\\n       | .inl j=>z.1.1 j\\n       | .inr (.inl j)=>z.1.2 j\\n       | .inr (.inr l)=>z.2 l))\\n#check (@nativeFreeOriginalPhysicalProductReadNoLossDec28 : ∀ {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (z:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin f→ℂ))\\n    (_zero:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord z=0),z=0)\\n#print axioms nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28\\n#print axioms nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28\\n#print axioms nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28\\n#print axioms nativeFreeOriginalPhysicalProductReadNoLossDec28\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28.lean\",\"original\":null,\"sha\":\"f4aae981ac5a472ea9011159604e1bd62bf1b6ea65dd4243c0cbcbc358ceda02\",\"bytes\":4267,\"content\":\"import ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28\\n\\nnamespace RectangularH3.Gale.Actual6110\\nopen Module LinearMap Submodule\\nopen scoped BigOperators\\nset_option autoImplicit false\\nnoncomputable section\\n\\n/-- The selected original Bank is proved literally (Fin b → Fin a → ℂ).\\nUse that Pi carrier explicitly in the existing raw full/polar/read\\nconstants. No alternative subspace or modified original operator is\\nintroduced. Every definition below is just the old selected constant. -/\\nabbrev nativeFreeOriginalLiteralFullDec28 {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ):\\n    Submodule ℂ (Fin b→Fin a→ℂ):=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y\\n\\nabbrev nativeFreeOriginalLiteralBothDec28 {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r):\\n    Submodule ℂ (Fin b→Fin a→ℂ):=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y i\\n\\nabbrev nativeFreeOriginalLiteralAllmarksDec28 {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ):\\n    (Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ):=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks x y\\n\\nabbrev nativeFreeOriginalLiteralLeftAtDec28 {a b:ℕ}(x:Fin a→ℂ)(j:Fin b):\\n    (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ:=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.leftAt x j\\n\\nabbrev nativeFreeOriginalLiteralRightAtDec28 {a b:ℕ}(y:Fin b→ℂ)(i:Fin a):\\n    (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ:=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.rightAt y i\\n\\n/-- All old raw declarations, when ascribed the original Pi carrier,\\nare definitionally exactly the actual literal carrier constants. -/\\ntheorem nativeFreeOriginalLiteralCarrierHasTheExactlySameFiveSelectedRawObjectsDec28\\n    {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r):\\n    nativeFreeOriginalLiteralFullDec28 x y=\\n      (show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)∧\\n    nativeFreeOriginalLiteralBothDec28 x y i=\\n      (show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y i)∧\\n    nativeFreeOriginalLiteralAllmarksDec28 x y=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks x y)∧\\n    (∀j:Fin b,nativeFreeOriginalLiteralLeftAtDec28 (x i) j=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.leftAt (x i) j))∧\\n    (∀j:Fin a,nativeFreeOriginalLiteralRightAtDec28 (y i) j=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.rightAt (y i) j)):=\\n  ⟨rfl,rfl,rfl,fun _=>rfl,fun _=>rfl⟩\\n\\n/-- These are the three actual original equations tested by the\\npreviously failing raw Bank membership and map-application probes.\\nThe Pi carrier restores all coercions without changing the input. -/\\ntheorem nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28\\n    {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r)(F:Fin b→Fin a→ℂ):\\n    F∈nativeFreeOriginalLiteralBothDec28 x y i ↔\\n      nativeFreeOriginalLiteralAllmarksDec28 x y F=0 ∧\\n      (LinearMap.pi (fun j=>nativeFreeOriginalLiteralLeftAtDec28 (x i) j)) F=0 ∧\\n      (LinearMap.pi (fun j=>nativeFreeOriginalLiteralRightAtDec28 (y i) j)) F=0:=Iff.rfl\\n\\ntheorem nativeFreeOriginalLiteralLeftAtApplyDec28 {a b:ℕ}(x:Fin a→ℂ)(j:Fin b)(F:Fin b→Fin a→ℂ):\\n    nativeFreeOriginalLiteralLeftAtDec28 x j F=∑i,x i*F j i:=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.left_apply x j F\\n\\ntheorem nativeFreeOriginalLiteralRightAtApplyDec28 {a b:ℕ}(y:Fin b→ℂ)(j:Fin a)(F:Fin b→Fin a→ℂ):\\n    nativeFreeOriginalLiteralRightAtDec28 y j F=∑i,y i*F i j:=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.right_apply y j F\\n\\ntheorem nativeFreeOriginalLiteralAllMarksApplyDec28 {a b r:ℕ}\\n    (x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(F:Fin b→Fin a→ℂ)(q:Fin r):\\n    nativeFreeOriginalLiteralAllmarksDec28 x y F q=∑j,y q j*(∑i,x q i*F j i):=\\n  RectangularH3.Gale.RawArbitraryFieldDimensionDec26.point_apply (x q) (y q) F\\n\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28.audit.lean\",\"original\":null,\"sha\":\"bf62182c1c96bd7c6cb0992ddda7dc5583833c8b3b669fbd9480120f8ecb4f73\",\"bytes\":4505,\"content\":\"import TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28\\nnamespace RectangularH3.Gale.Actual6110\\nopen Module LinearMap Submodule\\nopen scoped BigOperators\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@nativeFreeOriginalLiteralFullDec28 : ∀ {a b r:ℕ}(_x:Fin r→Fin a→ℂ)(_y:Fin r→Fin b→ℂ),Submodule ℂ (Fin b→Fin a→ℂ))\\n#print axioms nativeFreeOriginalLiteralFullDec28\\n#check (@nativeFreeOriginalLiteralBothDec28 : ∀ {a b r:ℕ}(_x:Fin r→Fin a→ℂ)(_y:Fin r→Fin b→ℂ)(_i:Fin r),Submodule ℂ (Fin b→Fin a→ℂ))\\n#print axioms nativeFreeOriginalLiteralBothDec28\\n#check (@nativeFreeOriginalLiteralAllmarksDec28 : ∀ {a b r:ℕ}(_x:Fin r→Fin a→ℂ)(_y:Fin r→Fin b→ℂ),(Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ))\\n#print axioms nativeFreeOriginalLiteralAllmarksDec28\\n#check (@nativeFreeOriginalLiteralLeftAtDec28 : ∀ {a b:ℕ}(_x:Fin a→ℂ)(_j:Fin b),(Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ)\\n#print axioms nativeFreeOriginalLiteralLeftAtDec28\\n#check (@nativeFreeOriginalLiteralRightAtDec28 : ∀ {a b:ℕ}(_y:Fin b→ℂ)(_i:Fin a),(Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ)\\n#print axioms nativeFreeOriginalLiteralRightAtDec28\\n#check (@nativeFreeOriginalLiteralCarrierHasTheExactlySameFiveSelectedRawObjectsDec28 : ∀ {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r),\\n    nativeFreeOriginalLiteralFullDec28 x y=\\n      (show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)∧\\n    nativeFreeOriginalLiteralBothDec28 x y i=\\n      (show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y i)∧\\n    nativeFreeOriginalLiteralAllmarksDec28 x y=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks x y)∧\\n    (∀j:Fin b,nativeFreeOriginalLiteralLeftAtDec28 (x i) j=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.leftAt (x i) j))∧\\n    (∀j:Fin a,nativeFreeOriginalLiteralRightAtDec28 (y i) j=\\n      (show (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.rightAt (y i) j)))\\n#print axioms nativeFreeOriginalLiteralCarrierHasTheExactlySameFiveSelectedRawObjectsDec28\\n#check (@nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28 : ∀ {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r)(F:Fin b→Fin a→ℂ),\\n    F∈nativeFreeOriginalLiteralBothDec28 x y i ↔\\n      nativeFreeOriginalLiteralAllmarksDec28 x y F=0 ∧\\n      (LinearMap.pi (fun j=>nativeFreeOriginalLiteralLeftAtDec28 (x i) j)) F=0 ∧\\n      (LinearMap.pi (fun j=>nativeFreeOriginalLiteralRightAtDec28 (y i) j)) F=0)\\n#print axioms nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28\\n#check (@nativeFreeOriginalLiteralLeftAtApplyDec28 : ∀ {a b:ℕ}(x:Fin a→ℂ)(j:Fin b)(F:Fin b→Fin a→ℂ),\\n    nativeFreeOriginalLiteralLeftAtDec28 x j F=∑i,x i*F j i)\\n#print axioms nativeFreeOriginalLiteralLeftAtApplyDec28\\n#check (@nativeFreeOriginalLiteralRightAtApplyDec28 : ∀ {a b:ℕ}(y:Fin b→ℂ)(j:Fin a)(F:Fin b→Fin a→ℂ),\\n    nativeFreeOriginalLiteralRightAtDec28 y j F=∑i,y i*F i j)\\n#print axioms nativeFreeOriginalLiteralRightAtApplyDec28\\n#check (@nativeFreeOriginalLiteralAllMarksApplyDec28 : ∀ {a b r:ℕ}\\n    (x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(F:Fin b→Fin a→ℂ)(q:Fin r),\\n    nativeFreeOriginalLiteralAllmarksDec28 x y F q=∑j,y q j*(∑i,x q i*F j i))\\n#print axioms nativeFreeOriginalLiteralAllMarksApplyDec28\\n\\n-- The previously failing probes, now on the EXACT old objects\\n-- with their literal original Pi carrier ascriptions.\\nexample {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(i:Fin r)(F:Fin b→Fin a→ℂ)\\n    (h:F∈(show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y i)):\\n    (show (Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.allmarks x y) F=0:=\\n  ((nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28 x y i F).mp h).1\\n#check (fun {a b r:ℕ}(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)=>\\n    _root_.Module.finrank ℂ ↥(show Submodule ℂ (Fin b→Fin a→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28.types-axioms-names.json\",\"original\":null,\"sha\":\"aa78e538603f500d05f8f891ee667a4a649cdff50716aaf0e8a79044893600c5\",\"bytes\":484,\"content\":\"[\\\"nativeFreeOriginalLiteralFullDec28\\\",\\\"nativeFreeOriginalLiteralBothDec28\\\",\\\"nativeFreeOriginalLiteralAllmarksDec28\\\",\\\"nativeFreeOriginalLiteralLeftAtDec28\\\",\\\"nativeFreeOriginalLiteralRightAtDec28\\\",\\\"nativeFreeOriginalLiteralCarrierHasTheExactlySameFiveSelectedRawObjectsDec28\\\",\\\"nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28\\\",\\\"nativeFreeOriginalLiteralLeftAtApplyDec28\\\",\\\"nativeFreeOriginalLiteralRightAtApplyDec28\\\",\\\"nativeFreeOriginalLiteralAllMarksApplyDec28\\\"]\\n\"},{\"name\":\"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.lean\",\"original\":\"aee279eeb332fb27597cb1ff0227d59638ddfea307302d38368cb664c45bef8c\",\"sha\":\"6675d43ab89c38dde0b5b33a2d9874a9347d90977cf6a922680330dfb1f331e8\",\"bytes\":9176,\"content\":\"import TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28\\n\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n\\n/-- Actual full-width free and anchored chart at its own true regular raw\\nL. The original nodal all-r kernel and every selected owner are sent by\\nONE common physical read to exactly their real full-f graph and cut.\\nReverse onto-ness is the existing accepted dimension theorem on the\\noriginal marks, not an independently manufactured form. -/\\ntheorem nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\n    {B u f E d r m:ℕ}(dim:B=d+u)(b2:2≤B+1)\\n    (he:E=2*(B+1)+f)(size:r+E=(3+(u+f))*(B+1))\\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (v:Fin (B+1)→ℂ)(hv:Function.Injective v)\\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\\n    (geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (_root_.LinearMap.ker (u2OriginalSumCovector1254 ℂ B)))\\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\\n       u2OriginalSumCovector1254 ℂ B Y=1)\\n    (good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw):\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\\n       _root_.Module.finrank ℂ ↥(nativeFreeOriginalLiteralFullDec28 x y)=E ∧\\n       ∃iso:↥(nativeFreeOriginalLiteralFullDec28 x y)≃ₗ[ℂ](Fin E→ℂ),\\n         ∀i,((nativeFreeOriginalLiteralBothDec28 x y (pos i)).comap (nativeFreeOriginalLiteralFullDec28 x y).subtype).map iso.toLinearMap=\\n            nativeFreeActualCutPolarDec28 ord v raw (lab i):=by\\n  classical\\n  choose θ bas Y eig anc norm using geo\\n  let rel:Fin u⊕Fin f≃Fin (u+f):=finSumFinEquiv\\n  let sel:Fin u↪Fin (u+f):=⟨fun l=>rel (.inl l),fun _ _ h=>Sum.inl.inj (rel.injective h)⟩\\n  let free(l:Fin f):=rel (.inr l)\\n  have cover(t:Fin (u+f)):(∃i,sel i=t)∨(∃l,free l=t):=by\\n    cases eq:rel.symm t with\\n    | inl i=>exact .inl ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\\n    | inr i=>exact .inr ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\\n  let S:=M2PartialLabels6592135 (B+1) (u+f) u\\n  let axis:M2TrueAxis6592135 (u+f)≃Fin (3+(u+f)):=finSumFinEquiv\\n  let idx:S≃Fin r:=Fintype.equivOfCardEq ((nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28 (B:=B) (u:=u) (f:=f) he size).trans (Fintype.card_fin r).symm)\\n  let pos:(Fin (m+1)⊕Fin m)↪Fin r:=⟨fun i=>idx (.inl (lab i)),fun _ _ h=>lab.injective (Sum.inl.inj (idx.injective h))⟩\\n  let L(t:Fin (u+f)):=u2EntireOriginalL1342 raw (rel.symm t)\\n  let scale(t:Fin (u+f)):=θ (rel.symm t)\\n  let basis(t:Fin (u+f)):=bas (rel.symm t)\\n  let g:Fin (B+1)→ℂ:=Pi.single 0 1\\n  let β:=u2OriginalSumCovector1254 ℂ B\\n  have βi(i:Fin (B+1)):β (Pi.single i 1)=1:=by\\n    change (∑j,(Pi.single i 1:Fin (B+1)→ℂ) j)=1\\n    simp [Pi.single_apply]\\n  have srel(l:Fin u):rel.symm (sel l)=Sum.inl l:=rel.symm_apply_apply (.inl l)\\n  let YY(l:Fin u):=Y (.inl l)\\n  have eigA(t:Fin (u+f))(l:Fin B):L t ((basis t l).val)=scale t l • ((basis t l).val):=eig _ _\\n  have ancA(l:Fin u):YY l-L (sel l) (YY l)=g:=by simpa only [YY,L,srel,g] using anc (.inl l)\\n  let px:=RectangularH3.Gale.m2PartialXLarge6592135 sel (fun j=>v j^2) v scale\\n  let py:=RectangularH3.Gale.m2PartialYLarge6592135 (b:=B+1) (f:=u+f) (u:=u) (fun t l=>(basis t l).val) YY\\n  let x(t:Fin r)(j:Fin (3+(u+f))):=px (idx.symm t) (axis.symm j)\\n  let y(t:Fin r):=py (idx.symm t)\\n  let take:(Fin (B+1)→Fin (3+(u+f))→ℂ)→ₗ[ℂ](Fin (B+1)→M2TrueAxis6592135 (u+f)→ℂ):=\\n    {toFun:=fun F j t=>F j (axis t),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}\\n  let read:=RectangularH3.Gale.m2LargeCommonRead6592135 free L g\\n  let num:=nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord\\n  let real:=num.comp (read.comp take)\\n  let K(i:Fin (m+1)⊕Fin m):=nativeFreeActualCutPolarDec28 ord v raw (lab i)\\n  obtain ⟨dims,top,_,_,_⟩:=nativeFreeGoodRawRecoversEveryGenuineCutAndSenderReceiverFourteenDec28 dim ord v lab raw good\\n  have spans:(⨆i,K i)=⊤:=by\\n    apply top_unique\\n    change Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))=⊤ at top\\n    rw [←top]\\n    apply Finset.sup_le\\n    intro i _\\n    exact le_iSup K (.inl i)\\n  have toAnn(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈nativeFreeOriginalLiteralBothDec28 x y (pos i)):RectangularH3.Nodal.Ann px py (.inl (lab i)) (take F):=by\\n    obtain ⟨radial,lft,rgt⟩:=(nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28 x y (pos i) F).mp mem\\n    have reindex(t:S)(j:Fin (B+1)):\\n        (∑l:Fin (3+(u+f)),x (idx t) l*F j l)=(∑a,px t a*(take F) j a):=by\\n      rw [←axis.sum_comp (fun l:Fin (3+(u+f))=>x (idx t) l*F j l)]\\n      simp only [x,Equiv.symm_apply_apply,take,LinearMap.coe_mk,AddHom.coe_mk]\\n    refine ⟨?_,?_,?_⟩\\n    · intro q\\n      have hh:=congrFun radial (idx q)\\n      simpa only [nativeFreeOriginalLiteralAllMarksApplyDec28,y,Equiv.symm_apply_apply,Pi.zero_apply,reindex] using hh\\n    · intro a\\n      have hh:=congrFun rgt (axis a)\\n      simp only [LinearMap.pi_apply,nativeFreeOriginalLiteralRightAtApplyDec28,Pi.zero_apply] at hh\\n      change (∑j,py (idx.symm (idx (.inl (lab i)))) j*F j (axis a))=0 at hh\\n      rw [Equiv.symm_apply_apply] at hh\\n      exact hh\\n    · intro j\\n      have hh:=congrFun lft j\\n      simp only [LinearMap.pi_apply,nativeFreeOriginalLiteralLeftAtApplyDec28,Pi.zero_apply] at hh\\n      change (∑l,x (idx (.inl (lab i))) l*F j l)=0 at hh\\n      exact (reindex _ j).symm.trans hh\\n  have pair(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈nativeFreeOriginalLiteralBothDec28 x y (pos i)):real F∈K i ∧ (real F=0→F=0):=by\\n    let H:=take F\\n    let phys:=read H\\n    have rd:=RectangularH3.Gale.m2_large_ann_joint_recovery6592135 sel free cover v (fun j=>v j^2) hv scale β basis L g\\n        (βi 0) βi eigA YY ancA (fun l=>norm (.inl l)) (lab i) H (toAnn i F mem)\\n    let R:trueRow1606 (K:=ℂ) (lab i):=⟨phys.1.1,LinearMap.mem_ker.mpr rd.1⟩\\n    have sl(j:Fin (B+1)):phys.1.2 j= -(v (lab i)+v j)*R.val j:=by\\n      change phys.1.2 j= -(v (lab i)+v j)*phys.1.1 j\\n      rw [rd.2.1 j]\\n      by_cases h:lab i=j\\n      · subst j;rw [rd.1,mul_zero,mul_zero]\\n      · have ne:v (lab i)-v j≠0:=sub_ne_zero.mpr (fun eq=>h (hv eq))\\n        field_simp [ne]\\n        ring\\n    have usedA(l:Fin u)(j:Fin (B+1)):L (sel l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inl l) (lab i) j):=by\\n      simpa only [L,srel] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inl l) (lab i) j\\n    have usedF(l:Fin f)(j:Fin (B+1)):L (free l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inr l) (lab i) j):=by\\n      simpa only [L,free,Equiv.symm_apply_apply] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inr l) (lab i) j\\n    have freeRead(l:Fin f):phys.2 l=∑j,eval raw (u2RawCutVector1314 (.inr l) (lab i) j)*R.val j:=by\\n      have hh:=rd.2.2.1 l\\n      change phys.2 l=∑j,L (free l) (Pi.single (lab i) 1) j*R.val j at hh\\n      simpa only [usedF] using hh\\n    have anchor:R∈(nativeFreeActualAnchorRowsDec28 raw (lab i)).ker:=by\\n      apply LinearMap.mem_ker.mpr;funext l\\n      have hh:=rd.2.2.2.1 l\\n      change (∑j,(g j+L (sel l) (Pi.single (lab i) 1) j)*R.val j)=0 at hh\\n      change (∑j,(g j+eval raw (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j)=0\\n      simpa only [usedA] using hh\\n    let A:=nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) (lab i)\\n    have eqReal:real F=A R:=by\\n      funext j\\n      obtain ⟨q,rfl⟩:=ord.symm.surjective j\\n      have coords:=nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (lab i) R\\n      have atq:=nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 ord phys q\\n      rcases q with k|k|l\\n      · exact atq.trans (coords.1 k).symm\\n      · exact atq.trans ((sl k).trans (coords.2.1 k).symm)\\n      · exact atq.trans ((freeRead l).trans (coords.2.2 l).symm)\\n    constructor\\n    · rw [eqReal]\\n      exact ⟨R,anchor,rfl⟩\\n    · intro zr\\n      have zeroPhys:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord phys=0:=zr\\n      have zeroH:=rd.2.2.2.2 (nativeFreeOriginalPhysicalProductReadNoLossDec28 ord phys zeroPhys)\\n      funext j a\\n      obtain ⟨k,rfl⟩:=axis.surjective a\\n      exact congrFun (congrFun zeroH j) k\\n  obtain ⟨amount,e,_,all⟩:=\\n    RectangularH3.Gale.u2_the_same_forward_read_on_the_actual_source_polar_of_each_selected_mark_recovers_the_whole_unaugmented_nodal_kernel_and_the_exact_individual_postcut_planes_without_a_reverse_constructor_dec27\\n      (show 2≤3+(u+f) by omega) b2 size (show E=d+(3+(u+f)+(B+1)-2) by omega)\\n      (show _root_.Module.finrank ℂ (Fin E→ℂ)=E by simp) x y pos real K dims spans\\n      (fun i F h=>(pair i F h).1) (fun i F h=>(pair i F h).2)\\n  exact ⟨x,y,pos,amount,e,all⟩\\n\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.audit.lean\",\"original\":\"161dd138c998b00b7d675a767a13cc73086e08638f5876bd25fc18d39a8016c9\",\"sha\":\"193835a82229b9088efa72ad21b35dfd726997a1d271f480ecde9ff6b376001c\",\"bytes\":2075,\"content\":\"import OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28 : ∀ {B u f E d r m:ℕ}(_dim:B=d+u)(_b2:2≤B+1)\\n    (_he:E=2*(B+1)+f)(_size:r+E=(3+(u+f))*(B+1))\\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (v:Fin (B+1)→ℂ)(_hv:Function.Injective v)\\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\\n    (_geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (_root_.LinearMap.ker (u2OriginalSumCovector1254 ℂ B)))\\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\\n       u2OriginalSumCovector1254 ℂ B Y=1)\\n    (_good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw),\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\\n       _root_.Module.finrank ℂ ↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))=E ∧\\n       ∃iso:↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))≃ₗ[ℂ](Fin E→ℂ),\\n         ∀i,(((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i))).comap ((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)).subtype).map iso.toLinearMap=\\n            nativeFreeActualCutPolarDec28 ord v raw (lab i))\\n#print axioms nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.lean\",\"original\":\"3d4554a0c4743508a6b9e3eb07654ceb75d03c51aa5a811cb8771d82e77c39e6\",\"sha\":\"5f3c5cbb9dc0fc060f3f8354e18aa9a6852ca9a4bc67456b0b2bbfdc7a78dcac\",\"bytes\":3431,\"content\":\"import OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2\\n\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n\\n/-- Actual one-roster local donor for the final original p=0 root consumer,\\nin the full-width free-row branch, with all physical variables chosen once.\\nIt needs ONLY the true numeric paper constraints, not a rank oracle or\\nan independent eigen/mark/owner supplier. The common root consumer then\\nhandles full-r relabelling and the true ordinary/mixed row split. -/\\ntheorem actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\\n    {B f u d E r m s:ℕ}(he:E=2*(B+1)+f)(dim:B=d+u)\\n    (size:r+E=(3+(u+f))*(B+1))\\n    (b2:2≤B+1)(dp:2≤d)(up:2≤u)(mass:E=m*d+s)\\n    (sd:s≤d)(fill:s≤m)(fit:d-s≤m-s+1)(room:2*m+1≤B+1):\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n        (pos:(Fin (m+1)⊕Fin m)↪Fin r)(iso:↥(nativeFreeOriginalLiteralFullDec28 x y)≃ₗ[ℂ](Fin E→ℂ))\\n        (K:(Fin (m+1)⊕Fin m)→Submodule ℂ (Fin E→ℂ)),\\n      (∀i,((nativeFreeOriginalLiteralBothDec28 x y (pos i)).comap (nativeFreeOriginalLiteralFullDec28 x y).subtype).map iso.toLinearMap=K i) ∧\\n      (∀i,_root_.Module.finrank ℂ (K i)=d) ∧\\n      (⨆i:Fin (m+1),K (.inl i))=⊤ ∧\\n      _root_.Module.finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d ∧\\n      (∀g:Fin m→Fin E→ℂ,(∀i,g i∈K (.inr i))→(∑i,g i)=0→∀i,g i=0) ∧\\n      (∀g:Fin (m+1)→Fin E→ℂ,(∀i,g i∈K (.inl i))→(∑i,g i)=0→g≠0→\\n          span ℂ (Set.range g)⊔(⨆i:Fin m,K (.inr i))=⊤):=by\\n  classical\\n  have physicalCard:Fintype.card (Fin E)=Fintype.card (Real6110Outputs1606 (B+1) f):=by\\n    change Fintype.card (Fin E)=Fintype.card (Fin (B+1)⊕(Fin (B+1)⊕Fin f))\\n    simp only [Fintype.card_fin,Fintype.card_sum]\\n    omega\\n  let ord:Fin E≃Real6110Outputs1606 (B+1) f:=Fintype.equivOfCardEq physicalCard\\n  let lab:(Fin (m+1)⊕Fin m)↪Fin (B+1):=finSumFinEquiv.toEmbedding.trans\\n    (Fin.castLEEmb (show (m+1)+m≤B+1 by omega))\\n  obtain ⟨v,hv,_,every⟩:=\\n    actual_full_width_free_pzero_has_one_regular_original_raw_table_before_each_roster_with_all_physical_rank_tests_and_the_entire_native_eigen_roster_dec28\\n       he dim ord dp up mass sd fill fit\\n  obtain ⟨raw,good,geo⟩:=every lab\\n  obtain ⟨x,y,pos,_,iso,same⟩:=\\n    nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\n       dim b2 he size ord v hv raw lab geo good\\n  let K(i:Fin (m+1)⊕Fin m):=nativeFreeActualCutPolarDec28 ord v raw (lab i)\\n  obtain ⟨dims,full,md,direct,all⟩:=nativeFreeGoodRawRecoversEveryGenuineCutAndSenderReceiverFourteenDec28 dim ord v lab raw good\\n  have sEq:Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))=⨆i:Fin (m+1),K (.inl i):=Finset.sup_univ_eq_iSup _\\n  have rEq:Finset.univ.sup (fun i:Fin m=>K (.inr i))=⨆i:Fin m,K (.inr i):=Finset.sup_univ_eq_iSup _\\n  refine ⟨x,y,pos,iso,K,same,dims,?_,?_,direct,?_⟩\\n  · exact sEq.symm.trans full\\n  · rwa [←rEq]\\n  · intro g mem zero nz\\n    rw [←rEq]\\n    exact all g mem zero nz\\n\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.audit.lean\",\"original\":\"b8a4338387d44f79292fb60d209713059c502426cd8109f4e91f30de30330213\",\"sha\":\"f7ea62d96ceba7bf4d73165127b94738b19ec5307567f763fbfb984ea687fee7\",\"bytes\":2019,\"content\":\"import ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28 : ∀ {B f u d E r m s:ℕ}(_he:E=2*(B+1)+f)(_dim:B=d+u)\\n    (_size:r+E=(3+(u+f))*(B+1))\\n    (_b2:2≤B+1)(_dp:2≤d)(_up:2≤u)(_mass:E=m*d+s)\\n    (_sd:s≤d)(_fill:s≤m)(_fit:d-s≤m-s+1)(_room:2*m+1≤B+1),\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n        (pos:(Fin (m+1)⊕Fin m)↪Fin r)(iso:↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))≃ₗ[ℂ](Fin E→ℂ))\\n        (K:(Fin (m+1)⊕Fin m)→Submodule ℂ (Fin E→ℂ)),\\n      (∀i,(((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i))).comap ((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)).subtype).map iso.toLinearMap=K i) ∧\\n      (∀i,_root_.Module.finrank ℂ (K i)=d) ∧\\n      (⨆i:Fin (m+1),K (.inl i))=⊤ ∧\\n      _root_.Module.finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d ∧\\n      (∀g:Fin m→Fin E→ℂ,(∀i,g i∈K (.inr i))→(∑i,g i)=0→∀i,g i=0) ∧\\n      (∀g:Fin (m+1)→Fin E→ℂ,(∀i,g i∈K (.inl i))→(∑i,g i)=0→g≠0→\\n          span ℂ (Set.range g)⊔(⨆i:Fin m,K (.inr i))=⊤))\\n#print axioms actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\\nend\\nend RectangularH3.Gale.Actual6110\\n\"}]")
for v in r5_patches:
 dest=cap/v['name']
 if v['original'] is None:
  assert not dest.exists(),v['name']
 else:
  assert H(dest.read_bytes())==v['original'],v['name']
 b=v['content'].encode();assert len(b)==v['bytes'] and H(b)==v['sha'],v['name']
 dest.write_bytes(b)
# The candidate original failed audit is preserved separately. Its
# ten named checks have unchanged statements. The three probes are
# not discarded, but are transported with exact original Pi ascriptions
# and rechecked inside the adapter audit.
(cap/(pre+'.audit.lean')).write_bytes((cap/(pre+'.named-audit.lean')).read_bytes())
(cap/(pre+'.types-axioms-names.json')).write_text("[\"nativeFreeOriginalNodalBankCarrierIsLiterallyTheOldPiTypeDec28\",\"nativeFreeOriginalNodalBankAddCommMonoidDec28\",\"nativeFreeOriginalNodalBankAddCommGroupDec28\",\"nativeFreeOriginalNodalBankComplexModuleDec28\",\"nativeFreeOriginalPartialLabelsFintypeDec28\",\"nativeFreeOriginalTrueAxisFintypeDec28\",\"nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28\",\"nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28\",\"nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28\",\"nativeFreeOriginalPhysicalProductReadNoLossDec28\"]\n")
(cap/"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.types-axioms-names.json").write_text("[\"nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\"]\n")
(w/'results'/'STAGE10-R5-V84-REUSED-STRICT-K-CANDIDATE-EXACT-PI-CARRIER-ADAPTER-RECEIPT.json').write_text(json.dumps({'actual_v84_job':161739447342,'candidate_sha256':H(candidate),'candidate_raw_sha256':H(fs[pre+'.olean']),'candidate_archive_member_count':len(fs)-1,'candidate_git':'38978d42faafaadbcf2929a700e89b70f5ce1531','candidate_path':"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161739447342-H3-UNACCEPTED-CANDIDATE-Actual-Free-Native-Original-Physical-Stage-101-Strict-Pending-TYPE-AXIOMS-Dec28.tar.xz.b64.txt",'candidate_strict_seconds':2.24,'candidate_independent_K_seconds':5.34,'candidate_failure':'only the three extra membership, map application and carrier CoeSort probes; raw not accepted as full preflight until adapter','literal_adapter':'exact original Pi ascriptions of original selected raw full/both/allmarks/leftAt/rightAt; equality rfl; no altered Bank definition, no unsafe reducibility, no extra axiom','source_patches':[{k:v[k]for k in ('name','original','sha','bytes')}for v in r5_patches]},indent=2)+'\n')
print('REUSED_ACTUAL_V84_STAGE101_STRICT_AND_INDEPENDENT_K_RAW',H(fs[pre+'.olean']),'NO_RECOMPILATION_OR_K_REPEAT',flush=True)

basepins=json.loads(pack['R4-EXACT-25-BASE-RAW.json']);assert len(basepins)==25
restored={}
for obj in index['prior_r4_exact']:
 b=get(obj['commit'],obj['path'])
 if obj['base64']:b=base64.b64decode(b''.join(b.split()),validate=True)
 assert len(b)==obj['bytes'] and H(b)==obj['sha256'],obj['name']
 fs=unpack(b)
 for n,raw in fs.items():
  if not re.fullmatch(r'(raw|accepted)/[A-Za-z0-9_]+\.olean',n):continue
  stem=pathlib.PurePosixPath(n).stem
  if stem not in basepins:continue
  pins=basepins[stem]
  assert len(raw)==pins['bytes'] and H(raw)==pins['sha256'],stem
  if stem in restored:assert restored[stem]==raw,stem
  restored[stem]=raw
 if obj['name']=='base14-r2':
  for n,key in [('all-actual-standard-and-runtime-facets-r2.tsv.gz','base_gz_SHA'),('mathlib-cache-roots.txt','base_roots_SHA')]:
   assert H(fs[n])==index['standard'][key];(cap/'base'/n).write_bytes(fs[n])
 print('EXACT_PRIOR_R4_ARCHIVE',obj['name'],len(fs)-1,flush=True)
assert set(restored)==set(basepins),(set(basepins)-set(restored),set(restored)-set(basepins))
for n,raw in restored.items():(cap/'base'/'raw'/(n+'.olean')).write_bytes(raw)
print('EXACT_PRIOR_R4_RAW',len(restored),'NO_OLD_DONOR_REPLAY',flush=True)
FETCH

# Actual fixed runtime and mathlib, full 3698 standard+runtime facets checked.
ML=0df444a360eaa60ab8c11dca51a86af692955474; LVER=4.33.1
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 320 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o runtime.tar.zst
printf '%s  runtime.tar.zst\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 | sha256sum -c - | tee "$W/results/runtime-archive-sha.log"
timeout 180 tar --zstd -xf runtime.tar.zst
fixed_bin="$W/lean-$LVER-linux/bin";export PATH="$fixed_bin:$PATH" LEAN_NUM_THREADS=1
"$fixed_bin/lean" --version | tee "$W/results/runtime-lean-version.txt"
grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' "$W/results/runtime-lean-version.txt"
git init -q mathlib;git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 250 git -C mathlib fetch -q --depth=1 --no-tags origin "$ML"
git -C mathlib checkout -q --detach FETCH_HEAD;test "$(git -C mathlib rev-parse HEAD)" = "$ML"
cd "$W/mathlib"
printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c - | tee "$W/results/mathlib-manifest-pin.log"
mapfile -t DIRECT < <(cat "$W/cap/base/mathlib-cache-roots.txt" "$W/cap/additional-mathlib-cache-roots.txt" "$W/cap/STAGE7-EXACT-ADD-MATHLIB-CACHE-ROOTS.txt" "$W/cap/ONLY-OLD-SPECTRAL-STANDARD-ADD-CACHE-ROOTS.txt" "$W/cap/PHYSICAL-ADDITIONAL-THREE-CACHE-ROOTS.txt" | LC_ALL=C sort -u)
(( ${#DIRECT[@]} > 0 ))
timeout 800 lake exe cache get "${DIRECT[@]}"
git diff --exit-code -- lake-manifest.json lean-toolchain
LP=$(lake env printenv LEAN_PATH);export STDPATH=$(python3 -c 'import os,sys;print(":".join(os.path.realpath(p) for p in sys.argv[1].split(":") if p))' "$LP")
RV="$W/lean-$LVER-linux/lib/lean";export RV
python3 - "$W" <<'STDVERIFY' | tee "$W/results/standard-facets.log"
import os,sys,pathlib,hashlib,gzip,json
w=pathlib.Path(sys.argv[1]);cap=w/'cap';idx=json.loads((w/'pinned-index.json').read_text())
lp=[pathlib.Path(x).resolve() for x in os.environ['STDPATH'].split(':') if x]+[pathlib.Path(os.environ['RV']).resolve()]
core=pathlib.Path(os.environ['RV']).resolve()
def label(p):
 if p==core:return 'lean-runtime'
 parts=p.parts
 if '.lake' in parts and 'packages' in parts:return 'mathlib-package:'+parts[parts.index('packages')+1]
 if p.as_posix().endswith('/mathlib/.lake/build/lib/lean'):return 'mathlib-main'
 return 'other'
lookup={};rows=set();matched=absent=0
old=gzip.open(cap/'base'/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt').read().splitlines()
new=(cap/'EXTRA-SEVEN-STANDARD-FACETS.tsv').read_text().splitlines();assert len(new)==42
more7=(cap/'STAGE7-ONLY-ADDITIONAL-EXACT-STANDARD-FACETS.tsv').read_text().splitlines();assert len(more7)==1536
more8=(cap/'ONLY-OLD-SPECTRAL-STANDARD-ADD-FACETS.tsv').read_text().splitlines();assert len(more8)==2790
morephys=(cap/'PHYSICAL-ONLY-22-ADDITIONAL-EXACT-STANDARD-FACETS.tsv').read_text().splitlines();assert len(morephys)==132
for row in old+new+more7+more8+morephys:
 n,provider,ext,sz,h=row.split('\t');assert (n,ext) not in rows;rows.add((n,ext))
 provider={'runtime':'lean-runtime','mathlib':'mathlib-main'}.get(provider,provider)
 if n not in lookup:
  rel=n.replace('.','/')+'.olean';p=next((d for d in lp if (d/rel).is_file()),None)
  assert p and label(p)==provider,(n,p,provider)
  lookup[n]=p/rel
 p=lookup[n].with_suffix(ext)
 if sz=='-':
  assert not p.exists(),(n,ext);absent+=1;continue
 assert p.is_file() and p.stat().st_size==int(sz)
 with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h,(n,ext)
 matched+=1
wanted=set((cap/'PHYSICAL-ALL-4441-STANDARD-MODULES.txt').read_text().splitlines())
assert set(lookup)==wanted and len(wanted)==4441
assert matched==6*4441 and absent==0,(matched,absent)
print('EXACT_FIXED_STANDARD_RUNTIME_MODULES',len(lookup),'PRESENT_FACETS',matched,'ABSENT_FACETS',absent,flush=True)
STDVERIFY
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
CAP="$W/cap";R="$W/results"
export LEAN_PATH="$R:$CAP/base/raw:$STDPATH:$RV" LEAN_KERNEL_PATH="$R:$CAP/base/raw:$STDPATH:$RV"
sel=SelectedActualOriginalFreeNativePrecutAndCutsOnExactU2R4Dec28
m1=ActualFreeNativeFullWidthBankAndAllOriginalRawAnchorCutsWithSameFreeRowsDec28R4
m2=OneGenuineFullWidthFreeNativePrecutAndItsSelectedZeroPrivateSenderAndReceiverDirectionsAllUseTheSameOriginalRawAnchorAndFreeArrayDec28R4
m3=ActualFullWidthFreePZeroAllOwnerSpacesReadFromOneRawAnchorAndFreeArrayWithExactSenderAndReceiverAndAllDirectionsDec28R3
m4=ActualFullWidthFreeGaleCutMatrixTopOnlyRangeIsTheSameAllOriginalOwnerPlanesAtExactlyTheUnchangedRawArrayDec28R4
m5=ActualFullWidthFreeRawGraphRankIsTheWholeOriginalBottomBillPlusItsTruePhysicalOwnerSumAtTheSameUnroundedLDec28R4
m6=OneActualFullWidthFreePrelandHasAllNativeGraphRankBillsAndEveryProjectiveSenderDirectionRaisedToFullRowRankOnTheSameFreeRawTableDec28R3
m7=ActualFullWidthFreePZeroOriginalNativeGraphAndAugmentedAllSenderDirectionRankPredicateIsOpenOnTheOneUnchangedRawLDec28R2
m8=OneActualFullWidthFreePZeroNativeRawTableHasTheWholeRegularSpectrumAndAllOriginalOwnerAndAugmentedRankBillsOnTheSamePhysicalPrelandDec28
selspec=SelectedActualFreeNativeRegularOriginalSpectralRootsOnCheckedPrelandDec28
genspec=KernelSelectActualFreeNativeRegularOriginalSpectralRootsOnCheckedPrelandDec28
m9=AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2
m101=ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28
m102=TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28
m10=OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2
m11=ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2
phys=SelectedActualFreeNativeAllRPhysicalOwnerAndForwardReadRootsOnCheckedOriginalRegularRawDec28
physgen=KernelSelectActualFreeNativeAllRPhysicalOwnerAndForwardReadRootsOnCheckedOriginalRegularRawDec28
for m in "$m9" "$m101" "$m102" "$m10" "$m11";do cp "$CAP/$m.lean" "$CAP/$m.audit.lean" "$CAP/$m.types-axioms-names.json" "$R/";done
cp "$CAP/$phys.requested-original-decls.txt" "$CAP/$phys.parent-imports.txt" "$CAP/$physgen.lean" "$CAP/AuditSelectedActualFreeNativeAllRPhysicalRootsDec28.lean" "$CAP/PHYSICAL-ORIGINAL-FIFTY-THREE-RAW-EXTERNAL-LOCATORS-ALL-EXACT-SHA-AND-42-SHARD-TRANSPORT.json" "$R/"
cp "$W/pinned-index.json" "$R/exact-donor-and-standard-index.json"
cd "$R"
printf '%s  %s\n%s\n%s\n' "$script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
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
emit_physical_selected_candidate() {
 local fail="$1" d="$W/physical-selected-candidate" outname artifact
 mkdir "$d"
 cp "$phys.olean" "$phys.olean.selected.tsv" "$phys.olean.compared.tsv" "$phys.requested-original-decls.txt" "$phys.parent-imports.txt" "$physgen.lean" AuditSelectedActualFreeNativeAllRPhysicalRootsDec28.lean PHYS-GENERATOR-STRICT.log PHYS-KERNEL-REPLAY.log CAPSULE-PIN.txt PHYSICAL-ORIGINAL-FIFTY-THREE-RAW-EXTERNAL-LOCATORS-ALL-EXACT-SHA-AND-42-SHARD-TRANSPORT.json "$d/"
 for f in PHYS-SELECTED-INDEPENDENT-K.log PHYS-SELECTED-TYPE-AXIOMS.log PHYS-SELECTED-TYPES-AXIOMS.json;do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 sha256sum "$m9.olean" > "$d/EXACT-PHYSICAL-PARENT.txt"
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: exact original proof doCheck replay succeeded; unresolved $fail. No official effect." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/phys-selected-candidate-sums";cp "$W/phys-selected-candidate-sums" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Selected-Original-Free-AllR-Physical-Exact-Replay-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
emit_physical_stage_candidate() {
 local m="$1" stage="$2" fail="$3" d="$W/physical-stage-$2-candidate" outname artifact
 mkdir "$d"
 cp "$m.olean" "$m.lean" "$m.audit.lean" "$m-STRICT.log" CAPSULE-PIN.txt standard-facets.log "$d/"
 for f in "$m-INDEPENDENT-K.log" "$m-TYPE-AXIOMS.log" "$m-EXACT-TYPES-AXIOMS.json";do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 sha256sum "$m8.olean" "$selspec.olean" > "$d/EXACT-PHYSICAL-PARENTS.txt"
 if (( stage>=10 ));then sha256sum "$m9.olean" "$phys.olean" >> "$d/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==102 || stage==10 || stage==11 ));then sha256sum "$m101.olean" >> "$d/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==10 || stage==11 ));then sha256sum "$m102.olean" >> "$d/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==11 ));then sha256sum "$m10.olean" >> "$d/EXACT-PHYSICAL-PARENTS.txt";fi
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: ordinary strict passed; unresolved $fail. No official effect." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/phys-stage-candidate-sums-$stage";cp "$W/phys-stage-candidate-sums-$stage" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Actual-Free-Native-Original-Physical-Stage-$stage-Strict-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
# Stage101 only named re-audit of actual strict+K raw; new Stage102 literal carrier, then 10/11 in the actual already accepted
# Stage9 + selected physical 53 environment. No earlier kernel replay or compilation.
for stage in 101 102 10 11;do
 if (( stage==101 ));then m="$m101";elif (( stage==102 ));then m="$m102";elif (( stage==10 ));then m="$m10";else m="$m11";fi
 if (( stage==101 ));then
   [[ "$(sha256sum "$m.olean"|cut -d' ' -f1)" == "cd311768411d89bcdd66d6b760b11b7c37e4a48a14389e6eda5cbeee17d17242" ]]
   grep -F 'Exit status: 0' "$m-STRICT.log" "$m-INDEPENDENT-K.log"
 else
   if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m-STRICT.log" 2>&1;then tail -180 "$m-STRICT.log";exit 75;fi
   if ! /usr/bin/time -v timeout 330 "$fixed_bin/leanchecker" -v "$m" > "$m-INDEPENDENT-K.log" 2>&1;then tail -140 "$m-INDEPENDENT-K.log";emit_physical_stage_candidate "$m" "$stage" K;exit 77;fi
 fi
 grep -F "replaying $m" "$m-INDEPENDENT-K.log"
 if ! /usr/bin/time -v timeout 240 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "$m.audit.lean" > "$m-TYPE-AXIOMS.log" 2>&1;then tail -140 "$m-TYPE-AXIOMS.log";emit_physical_stage_candidate "$m" "$stage" TYPE-AXIOMS;exit 76;fi
 if ! python3 - "$stage" "$m" <<'AUDIT'
import re,json,sys
from pathlib import Path
stage=int(sys.argv[1]);m=sys.argv[2];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
ns='RectangularH3.Gale.Actual6110.'
names=json.loads(Path(m+'.types-axioms-names.json').read_text());assert len(names)=={101:10,102:11,10:1,11:1}[stage]
want={ns+n for n in names};allowed={'propext','Classical.choice','Quot.sound'};found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<=allowed and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want,(found,want)
assert Path(m+'.audit.lean').read_text().count('#check (@')==len(names)
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':len(names),'axioms':found,'official_effect':'none; final common real original Grid consumer separate'},indent=2)+'\n')
AUDIT
 then emit_physical_stage_candidate "$m" "$stage" TYPE-AXIOMS-RECEIPT;exit 76;fi
 delta="$W/returned-stage-$stage";mkdir "$delta"
 cp "$m.olean" "$m.lean" "$m.audit.lean" "$m.types-axioms-names.json" "$m-STRICT.log" "$m-TYPE-AXIOMS.log" "$m-EXACT-TYPES-AXIOMS.json" "$m-INDEPENDENT-K.log" CAPSULE-PIN.txt exact-donor-and-standard-index.json PHYSICAL-ORIGINAL-FIFTY-THREE-RAW-EXTERNAL-LOCATORS-ALL-EXACT-SHA-AND-42-SHARD-TRANSPORT.json REUSED-ACTUAL-STAGE{1,2,3,4,5,6,7,8,9}-RECEIPT.json REUSED-ACTUAL-SPECTRAL-SELECTED-RECEIPT.json REUSED-ACTUAL-PHYSICAL-53-SELECTED-RECEIPT.json REUSED-EXACT-SELECTED-OLD-ROOTS.json standard-facets.log SEPARATE-TYPE-AUDIT-DELIMITER-ONLY-RECEIPT.json STAGE10-ORIGINAL-CARDINALITY-PREFLIGHT-SAME-EXACT-TYPE.json STAGE10-SELECTED-ORIGINAL-LABEL-AND-AXIS-FINTYPE-PREFLIGHT.json STAGE10-11-EXACT-ORIGINAL-BANK-AND-RANK-CARRIER-PREFLIGHT.json STAGE10-R2-V80-OBSERVED-COORDINATE-SMUL-AND-EXACT-NAMES-ONLY.json STAGE10-R5-V84-REUSED-STRICT-K-CANDIDATE-EXACT-PI-CARRIER-ADAPTER-RECEIPT.json "$delta/"
 if (( stage==101 ));then cp "$m.original-v84-failed-audit.lean" "$m-ORIGINAL-V84-FAILED-PROBES.log" ORIGINAL-V84-CANDIDATE-STATUS.txt ORIGINAL-V84-CANDIDATE-SHA256SUMS.txt ORIGINAL-V84-CANDIDATE-CAPSULE-PIN.txt "$delta/";fi
 sha256sum "$sel.olean" "$m1.olean" "$m2.olean" "$m3.olean" "$m4.olean" "$m5.olean" "$m6.olean" "$m7.olean" "$selspec.olean" "$m8.olean" > "$delta/EXACT-REAL-PRELAND-PARENT-SHA256SUMS.txt"
 if (( stage>=10 ));then sha256sum "$m9.olean" "$phys.olean" > "$delta/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==102 || stage==10 || stage==11 ));then sha256sum "$m101.olean" >> "$delta/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==10 || stage==11 ));then sha256sum "$m102.olean" >> "$delta/EXACT-PHYSICAL-PARENTS.txt";fi
 if (( stage==11 ));then sha256sum "$m10.olean" >> "$delta/EXACT-PHYSICAL-PARENTS.txt";fi
 (cd "$delta";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/sums-stage-$stage";cp "$W/sums-stage-$stage" SHA256SUMS
 outname=H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-$stage-Exact-Types-And-Independent-K-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
done
