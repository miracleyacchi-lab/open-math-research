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
# Exact selected R19 actual raw restored below, no donor bytes.
# The previously checked same-line theorem is orthogonal: ordinary import.
a=pinned['R16_actual_same_complex_line']
b=base64.b64decode(b''.join(get(a['git'],prefix+a['path']).split()),validate=True)
assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256'];fs=unpack(b);assert len(fs)-1==a['archive_members_sha']
raw=fs[a['member']];assert H(raw)==a['raw_sha'];(w/'results'/pathlib.PurePosixPath(a['member']).name).write_bytes(raw)
# No old44/six/R19 donor repeated transfer or replay.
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
# No 53 old physical donor transfer or old WIP source patch; actual selected53 restored below.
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
# Accepted Stage10/11 source comes from actual raw returned archives, no obsolete patch.
# Both carrier stages 101 and 102 are actual previously accepted
# ordinary strict, exact named types, standard axioms and independent K.
# Stage102 initially returned a candidate because the *receipt script*
# expected 11 names, but actual pinned source/audit/axioms have exactly
# ten. Exact same raw and original actual logs were separately verified.
# No original 1–9, selected physical53, 101 or 102 recompilation or K.
old_carriers=[{"stage":101,"stem":"ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28","bytes":69752,"sha256":"5a2661416b0864ee440a674cdbc9658b0366eeecd32399b70167c4b3d27115eb","members":37,"raw_sha256":"cd311768411d89bcdd66d6b760b11b7c37e4a48a14389e6eda5cbeee17d17242","types":10,"parts":[{"commit":"335af200d38c658df8a1ebbc8dee3c7490f0c21d","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161756441163-H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-101-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt","bytes":69752,"sha256":"5a2661416b0864ee440a674cdbc9658b0366eeecd32399b70167c4b3d27115eb"}]},{"stage":102,"stem":"TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28","bytes":16944,"sha256":"949cb08eeb36ca79e28ad602af59530e4fdc1c29736b8106207a4ebdad9a939a","members":14,"raw_sha256":"547b2e10056be763fbd65aa2140ec126b42f5892f2bee00ba1a793372348050f","types":10,"parts":[{"commit":"0ced9adfaa64e077683cd5e6c24eb806ab339e09","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161756441163-H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-102-Exact-Types-And-Independent-K-Dec28-Receipt-Corrected-From-Actual-Job161756441163.tar.xz.b64.txt","bytes":16944,"sha256":"949cb08eeb36ca79e28ad602af59530e4fdc1c29736b8106207a4ebdad9a939a"}]}]
for prior in old_carriers:
 bb=b''
 for part in prior['parts']:
  z=base64.b64decode(b''.join(get(part['commit'],part['path']).split()),validate=True)
  assert len(z)==part['bytes'] and H(z)==part['sha256'];bb+=z
 assert len(bb)==prior['bytes'] and H(bb)==prior['sha256']
 fs=unpack(bb);assert len(fs)-1==prior['members']
 stem=prior['stem'];raw=fs[stem+'.olean'];assert H(raw)==prior['raw_sha256']
 for check in ['STRICT','TYPE-AXIOMS','INDEPENDENT-K']:
  assert b'Exit status: 0' in fs[stem+'-'+check+'.log']
 receipt=json.loads(fs[stem+'-EXACT-TYPES-AXIOMS.json'])
 assert receipt['exact_type_examples']==10 and len(receipt['axioms'])==10 and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in receipt['axioms'].values())
 expected=json.loads(fs[stem+'.types-axioms-names.json']);assert len(expected)==10 and len(set(expected))==10
 assert set(receipt['axioms'])=={'RectangularH3.Gale.Actual6110.'+n for n in expected}
 audit_source=fs[stem+'.audit.lean'].decode()
 assert audit_source.count('#check (@')==10
 assert re.findall(r'^#check \(@(\w+)\s*:',audit_source,re.M)==expected
 assert re.findall(r'^#print axioms (\w+)',audit_source,re.M)==expected
 actual_log=fs[stem+'-TYPE-AXIOMS.log'].decode()
 found={}
 for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",actual_log,re.S):
  assert n not in found
  found[n]=[x.strip() for x in ax.split(',') if x.strip()]
 for n in re.findall(r"'([^']+)' does not depend on any axioms",actual_log):
  assert n not in found
  found[n]=[]
 assert found==receipt['axioms'] and 'sorryAx' not in actual_log
 if prior['stage']==102:
  assert set(re.findall(r'^(?:abbrev|theorem) (\w+)',fs[stem+'.lean'].decode(),re.M))==set(expected)
  assert not re.search(r'^.*\b(?:warning|error):',actual_log,re.M)
  assert 'RawArbitraryFieldDimensionDec26.full x y' in actual_log and '↥(have this :=' in actual_log
  assert receipt['actual_job']==161756441163 and len(receipt['three_original_probes_all_pass_in_fresh_actual_audit'])==3
  assert receipt['raw_sha256']==prior['raw_sha256'] and receipt['five_original_raw_constants_same_rfl_and_three_literal_equations_iff_rfl_verified']
  assert H(fs[stem+'.lean'])==receipt['source_sha256'] and H(fs[stem+'.audit.lean'])==receipt['audit_source_sha256']
  assert all(q in fs[stem+'.audit.lean'].decode() for q in receipt['three_original_probes_all_pass_in_fresh_actual_audit'])
 for ext in ['.lean','.audit.lean','.types-axioms-names.json']:(cap/(stem+ext)).write_bytes(fs[stem+ext])
 (w/'results'/(stem+'.olean')).write_bytes(raw)
 for ext in ['-STRICT.log','-TYPE-AXIOMS.log','-INDEPENDENT-K.log','-EXACT-TYPES-AXIOMS.json']:(w/'results'/(stem+ext)).write_bytes(fs[stem+ext])
 (w/'results'/('REUSED-ACTUAL-STAGE'+str(prior['stage'])+'-RECEIPT.json')).write_text(json.dumps({'archive':prior,'types_axioms':receipt,'replayed_again':False},ensure_ascii=False,indent=2)+'\n')
 print('REUSED_ACTUAL_PREVIOUS_CARRIER_STAGE',prior['stage'],H(raw),'STRICT_TYPE_AXIOMS_INDEPENDENT_K_NO_REPEAT',flush=True)
# The two real original p=0 full-r physical parents are consumed exactly.
accepted_tail=[{"stage":10,"stem":"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2","bytes":247740,"sha256":"8260c9208c5bb485ff16295b280fe86f22439ead6a6ded52e0753fa805ad9c8b","members":27,"raw_sha256":"04d38efbaf92125198adcafb9b2799badfec495e39ff4cc05cb5cf998bed0aa2","types":1,"parts":[{"commit":"80479b70cf246ed90069f6da502d575edc4dc4b9","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161799598841-H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-10-Exact-Types-And-Independent-K-R7-Dec28.tar.xz.b64.txt","bytes":247740,"sha256":"8260c9208c5bb485ff16295b280fe86f22439ead6a6ded52e0753fa805ad9c8b"}]},{"stage":11,"stem":"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2","bytes":152440,"sha256":"3631d4778f198acb45355e1ad8da50da25927b9dc074d49a3d15f7b5590f8848","members":27,"raw_sha256":"38133ace3f0d940f0919d140c11e40310baf9d8fef8f2a21c1d15cee0aa3dbf7","types":1,"parts":[{"commit":"7a93fe5a601088d033b6234c157e938665e0fab0","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161799598841-H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-11-Exact-Types-And-Independent-K-R7-Dec28.tar.xz.b64.txt","bytes":152440,"sha256":"3631d4778f198acb45355e1ad8da50da25927b9dc074d49a3d15f7b5590f8848"}]}]
assert [p['stage']for p in accepted_tail]==[10,11]
for prior in accepted_tail:
 bb=b''
 for part in prior['parts']:
  z=base64.b64decode(b''.join(get(part['commit'],part['path']).split()),validate=True)
  assert len(z)==part['bytes'] and H(z)==part['sha256'];bb+=z
 assert len(bb)==prior['bytes'] and H(bb)==prior['sha256']
 fs=unpack(bb);assert len(fs)-1==prior['members']
 stem=prior['stem'];raw=fs[stem+'.olean'];assert H(raw)==prior['raw_sha256']
 assert all(b'Exit status: 0' in fs[stem+'-'+kind+'.log'] for kind in ['STRICT','TYPE-AXIOMS','INDEPENDENT-K'])
 rec=json.loads(fs[stem+'-EXACT-TYPES-AXIOMS.json']);assert rec['exact_type_examples']==1 and len(rec['axioms'])==1 and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
 (w/'results'/(stem+'.olean')).write_bytes(raw)
 print('REUSED_TRUE_PZERO_FULL_R_PHYSICAL_PARENT',prior['stage'],H(raw),'NO_REPLAY',flush=True)
# All positive-private free-side source-only original escrow bytes.
# Apply only the two exact previously pinned carrier edits; no old raw changed.
escrow_path=ROOT+'U3-FullWidthFreePZero-Actual-Preland-Dec28/SOURCE-ONLY-WIP-Positive-Free-Positive-Private-Complete-Physical-AllR-and-Mixed-End-To-Grid-Three-Exact-Archives-Dec28.json'
b=get('2504a65c248b08cc07659aa8be64af75f226e92e',escrow_path)
assert len(b)==49641 and H(b)=='c50bcd591de16341d4e658efe3e030d6bcbd8796b00afbd17a2fe3921e202694'
escrow=json.loads(b);assert escrow['status'].startswith('SOURCE-ONLY WIP')
archives=[]
for a in escrow['archives']:
 z=base64.b64decode(a['base64'],validate=True)
 assert len(z)==a['bytes'] and H(z)==a['sha256']
 archives.append(unpack(z))
assert [len(fs)-1 for fs in archives][0]==37
assert [a['sha256'] for a in escrow['archives']]==['6aacf68e24eac290ae7d8d8ce8b85b5f9ee6807d7e55f177442b485067028c5b','aeb74864bbb4cae09f59f3b714a442b61006117ddd559b88aac89d3519a3f650','b150a22d4bb300880056c951fb96e600ca475bdf8e10c68b4574e45be8662433']
fs=archives[0];m=json.loads(fs['WIP-MANIFEST.json']);order=m['topological_new_module_order']
assert m['source_count']==m['audit_count']==10 and len(order)==10
pos=cap/'positive-sources';pos.mkdir()
srcpins={}
for stem in order:
 for ext in ['.lean','.audit.lean']:
  name=stem+ext;raw=fs['sources/'+name];(pos/name).write_bytes(raw);srcpins[name]={'original_wip_sha256':H(raw),'used_wip_sha256':H(raw)}
patch=archives[1]
for name,raw in patch.items():
 if not name.endswith('.lean'):continue
 assert name in srcpins and ('AnyActualRegular' in name or 'TheTrueFullWidthFreePositivePrivate' in name)
 (pos/name).write_bytes(raw);srcpins[name]['used_wip_sha256']=H(raw)
assert sum(v['original_wip_sha256']!=v['used_wip_sha256'] for v in srcpins.values())==3
assert len([n for n in patch if n.endswith('.lean')])==4
# The analogous typed S-coordinate repair was independently K-verified in
# actual v97 job161799598841 Stage10 (raw04d38efb...). Its arbitrary-private
# counterpart below is still source-only until this run; no old raw altered.
pos3='AnyActualRegularFullWidthFreeNativePrivateAndSharedOwnerRosterOnOneOriginalRawChartHasTheExactRankManyNodalKernelAndAllPhysicalPolarsDec28.lean'
raw=(pos/pos3).read_bytes();assert len(raw)==8884 and H(raw)=='248a70ee1b9ba309e3ba1e7b20bb03c9a9e07b6d19b88be004a4e8ab0db519ff'
old='      change (∑j,py (idx.symm (idx (.inl (lab i)))) j*F j (axis a))=0 at hh\n      rw [Equiv.symm_apply_apply] at hh\n      exact hh\n';new='      let t:S:=Sum.inl (lab i)\n      change (∑j,py (idx.symm (idx t)) j*F j (axis a))=0 at hh\n      have ht:idx.symm (idx t)=t:=idx.symm_apply_apply t\n      have hs:((∑j,py (idx.symm (idx t)) j*F j (axis a)):ℂ)=∑j,py t j*F j (axis a):=\n        congrArg (fun z:S=>∑j,py z j*F j (axis a)) ht\n      change (∑j,py t j*F j (axis a))=0\n      exact hs.symm.trans hh\n'
assert raw.decode().count(old)==1
raw2=raw.decode().replace(old,new).encode()
assert len(raw2)==9122 and H(raw2)=='afa979abdf09ef6e4a588779873bdabd7589391e59419082e4db8c6ce98e2544'
(pos/pos3).write_bytes(raw2);srcpins[pos3]['used_wip_sha256']=H(raw2)
srcpins[pos3]['actual_analogous_pzero_typed_rewrite_sha256']='04d38efbaf92125198adcafb9b2799badfec495e39ff4cc05cb5cf998bed0aa2'
assert sum(v['original_wip_sha256']!=v['used_wip_sha256'] for v in srcpins.values())==3
# v109 exact Stage2 observed frontend error only: condition already reduced
# to True (not h=h), so use the actual Init if_true with any Decidable True.
stem2='ActualFullFreePositivePrivateStackIsExactlyTheOriginalSenderGraphAndEachNativePrivateReceiverGraphWithOneTrueTopOnlyReadDec28';raw=(pos/(stem2+'.lean')).read_bytes()
assert H(raw)=='8c201572e9aa65349bb3697e4fb87ceb3cbab579a15fe3aad4877adfd4268833' and H((pos/(stem2+'.audit.lean')).read_bytes())=='3d6eff4c79a577500c7ee33defec1f4311af3a18451e9fdcb8dda3db050ba275'
old='        simp only [if_pos rfl,Q]\n';new='        simp only [if_true,Q]\n';assert raw.decode().count(old)==1
fixed=raw.decode().replace(old,new).encode();assert H(fixed)=='bb4adead8019d40eb8b1692925142f79b5532c0ddccbd8fd8d3cf07c7660b180'
(pos/(stem2+'.lean')).write_bytes(fixed);srcpins[stem2+'.lean']['used_wip_sha256']=H(fixed);srcpins[stem2+'.lean']['observed_actual_error_job']=161891649500
# v112 exact Stage6 frontend observed lemma application errors only:
# actual original already checked Dec27 source uses (Submodule.mem_iInf _).mpr.
# Instantiate the family explicitly, never introduce a new membership theorem.
stem6='AtAnActualFullFreePrivateRawWithAllRankTestsEveryTrueCutReceiverAndSurvivingPhysicalSenderIsRecoveredWithNoExtraGeometryDec28';raw=(pos/(stem6+'.lean')).read_bytes()
assert H(raw)=='1b79611a125d5db9395b376fc01f9baf9f6b76864871934ad17cb7b9f8e92a86' and H((pos/(stem6+'.audit.lean')).read_bytes())=='6ee37b1f4b25dcdb026b4b184f21360f392e7ad98b809875a004926997d344ce'
old6mp='Submodule.mem_iInf.mp priv h';new6mp='(Submodule.mem_iInf _).mp priv h';old6mpr='Submodule.mem_iInf.mpr ?_';new6mpr='(Submodule.mem_iInf _).mpr ?_';txt6=raw.decode();assert txt6.count(old6mp)==1 and txt6.count(old6mpr)==1
fixed=txt6.replace(old6mp,new6mp).replace(old6mpr,new6mpr).encode();assert H(fixed)=='a2ffeac00dcab1b89de07b96ae7ba5fc845d0f05c7bc4537dd63273f3b2b726a'
(pos/(stem6+'.lean')).write_bytes(fixed);srcpins[stem6+'.lean']['used_wip_sha256']=H(fixed);srcpins[stem6+'.lean']['observed_actual_error_job']=161909900141
# v116 observed Stage7: explicit subtype in the two genuine rank binders,
# and definitionally expose the exact old graph/sup let M/K before rewriting.
# No change to any statement or count, and the exact type audit has the same
# explicit coercion as the proof source.
stem7='TheGenuineSameRawFullFreePrivateSourcePaysAllInitialPrivateSharedAndPostPrivateRankBillsBeforeSpectrumDec28';st7raw=(pos/(stem7+'.lean')).read_bytes();st7audit=(pos/(stem7+'.audit.lean')).read_bytes()
assert H(st7raw)=='7179fbdf56f569b763394a8eb67d0ca702226db15bc1fa5e381436a3ed510c49' and H(st7audit)=='41dc71bacad468599aaa63d7e1ab1d6e7534185606a9ff0cbff3e25dc794bb5a'
fix7=[('finrank ℂ (Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (prs h j)))', 'finrank ℂ ↑(Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (prs h j)))'), ('finrank ℂ (Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (extra j)))', 'finrank ℂ ↑(Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (extra j)))'), ('    rw [sendfull,finrank_top,Module.finrank_pi,Fintype.card_fin] at e', '    change S.rank=(m+1)*(u+1)+finrank ℂ ↑(Finset.univ.sup (fun i:Fin (m+1)=>nativeFreeActualCutPolarDec28 ord v raw (snd i))) at e\n    rw [sendfull,finrank_top,Module.finrank_pi,Fintype.card_fin] at e'), ('    rw [mdP h,bill] at e', '    change (G h).rank=m*(u+1)+finrank ℂ ↑(Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (prs h j))) at e\n    rw [mdP h,bill] at e'), ('    rw [mdE,bill] at e', '    change H.rank=m*(u+1)+finrank ℂ ↑(Finset.univ.sup (fun j:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (extra j))) at e\n    rw [mdE,bill] at e'), ('  have count:=T.mulVecLin.finrank_range_add_finrank_ker', '  change finrank ℂ T.mulVecLin.ker≤k at rank\n  have count:=T.mulVecLin.finrank_range_add_finrank_ker')];st7text=st7raw.decode();st7audtext=st7audit.decode()
for old7,new7 in fix7:
 assert st7text.count(old7)==1;st7text=st7text.replace(old7,new7)
for old7,new7 in fix7[:2]:
 assert st7audtext.count(old7)==1;st7audtext=st7audtext.replace(old7,new7)
st7fixed=st7text.encode();st7afixed=st7audtext.encode();assert H(st7fixed)=='cd615e23ebb78045e7953d3a4a9c1524029f7320c6485fbdab216fcf303c106f' and H(st7afixed)=='94d78e7ce5559788d46dbd095db5a7ba35597f0c177dc6d9739eefb562bb2702'
for path7,data7 in [(stem7+'.lean',st7fixed),(stem7+'.audit.lean',st7afixed)]:
 (pos/path7).write_bytes(data7);srcpins[path7]['used_wip_sha256']=H(data7);srcpins[path7]['observed_actual_error_job']=161927665695;srcpins[path7]['prior_observed_stage7_coercion_let_error_job']=161920180010
# The first seven original WIP modules have no dependency on the pending
# shared U2 positive-private Rado/common all-r proof. Stages8 onward await
# those actual common kernel-verified parents; never treat them as supplied.
for i,stem in enumerate(order[:7],1):
 source=(pos/(stem+'.lean')).read_text();audit=(pos/(stem+'.audit.lean')).read_text()
 imports=re.findall(r'^import (\S+)',source,re.M)
 assert all(n not in order[i:] for n in imports)
 names=re.findall(r'^#print axioms (\w+)',audit,re.M);assert names and len(names)==len(set(names))
 assert len(re.findall(r'^example\b',audit,re.M))==len(names),(stem,names)
 (pos/(stem+'.types-axioms-names.json')).write_text(json.dumps(names)+'\n')
print('SOURCE_ONLY_POSITIVE_FREE_FIRST_SEVEN',len(order[:7]),'NO_NEW_PROOF_CHECK_YET',flush=True)
(pos/'FIRST-SEVEN-TOPOLOGICAL-MODULES.txt').write_text('\n'.join(order[:7])+'\n')
# Actual v109 Stage1 already strict/type/std3/K and dual immutable saved.
prior1={'commit':'2d91eed5996bcaa59ffabe1e8575f78f5352e89f','path':ROOT+'Returns/161891649500-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-1-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt','bytes':74068,'archive_sha256':'acd18a2405ec1513ab39287b80fbf24ef1fa6a3c94488b32ec0f5053810fb953','raw_sha256':'e9f875f87b194696d422f8a148c162d1c4d85d547fc63df4228a547c817943ac'}
z=base64.b64decode(b''.join(get(prior1['commit'],prior1['path']).split()),validate=True);assert len(z)==prior1['bytes'] and H(z)==prior1['archive_sha256'];fs1=unpack(z);assert len(fs1)-1==11
m1='ActualAnyFiniteFreeAndPrivateReceiverOwnerCutsAreOneOriginalAnchorArrayAndAnyOpenGoodNativeChartMeetsTheWholeOriginalSpectralRosterDec28';assert order[0]==m1
assert H(fs1[m1+'.olean'])==prior1['raw_sha256'] and H(fs1[m1+'.lean'])=='1d5bc1a5713e35976a5f2bade8731d3b0c134b1a7b6c2f30a0e9d8fa12ce13cd' and H(fs1[m1+'.audit.lean'])=='1c27d9163d941eec5240cfb2f590e249972fedddec786e4860d73ec5e4e68f4e'
assert fs1[m1+'.lean']==(pos/(m1+'.lean')).read_bytes() and fs1[m1+'.audit.lean']==(pos/(m1+'.audit.lean')).read_bytes()
assert fs1[m1+'.types-axioms-names.json']==(pos/(m1+'.types-axioms-names.json')).read_bytes()
rec=json.loads(fs1[m1+'-EXACT-TYPES-AXIOMS.json']);assert rec['exact_type_examples']==2 and len(rec['axioms'])==2 and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
for k in ('STRICT','TYPE-AXIOMS','INDEPENDENT-K'):assert b'Exit status: 0' in fs1[m1+'-'+k+'.log']
for n,data in fs1.items():
 if n.startswith(m1):(w/'results'/n).write_bytes(data)
(w/'results'/'REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-FIRST-STAGE-1.json').write_text(json.dumps({'verified_original_stage1':prior1,'prior_exact_type_std3_K':rec,'strict_or_kernel_replay_again':False},indent=2)+'\n')
print('REUSED_ACTUAL_V109_STAGE1_RAW_NO_PREVIOUS_PROOF_REPLAY',prior1['raw_sha256'],flush=True)
# Actual v112 Stage2–5 have all passed strict, exact types/std3 and independent K.
accepted_v112=[{'stage': 2, 'stem': 'ActualFullFreePositivePrivateStackIsExactlyTheOriginalSenderGraphAndEachNativePrivateReceiverGraphWithOneTrueTopOnlyReadDec28', 'commit': 'e1fc8792fd89899b8847304f695283d9d09b3163', 'filename': '161909900141-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-2-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 81988, 'archive_sha256': '3f1eebdc1beaabdbdc7f9dfabc5466853d22ef8c9f3ad1efceab67e7b543cfad', 'raw_sha256': '9133902f5edbad483789995a21cd474c26ba34559e21ac4cd70485f73b136b94', 'source_sha256': 'bb4adead8019d40eb8b1692925142f79b5532c0ddccbd8fd8d3cf07c7660b180', 'audit_sha256': '3d6eff4c79a577500c7ee33defec1f4311af3a18451e9fdcb8dda3db050ba275', 'exact_count': 3}, {'stage': 3, 'stem': 'AnyActualRegularFullWidthFreeNativePrivateAndSharedOwnerRosterOnOneOriginalRawChartHasTheExactRankManyNodalKernelAndAllPhysicalPolarsDec28', 'commit': 'e1fc8792fd89899b8847304f695283d9d09b3163', 'filename': '161909900141-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-3-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 213736, 'archive_sha256': '93c09c089dc5842ceea9f3b64608650d5bb3101d6ca3d2e041eece06fed10a71', 'raw_sha256': '5e5080754b4611f6b65d48502ab4398e9c1f9c9e3f058fb56887ce9880441dfd', 'source_sha256': 'afa979abdf09ef6e4a588779873bdabd7589391e59419082e4db8c6ce98e2544', 'audit_sha256': '798e83bb6f1c007c7a6babe752783641dfbe9829bf2fea051bb14b66bf3cea83', 'exact_count': 1}, {'stage': 4, 'stem': 'OriginalFullWidthFreePositivePrivateGraphRanksAndEveryRemainingDirectionAreOpenOnOneActualRawChartDec28', 'commit': 'e1fc8792fd89899b8847304f695283d9d09b3163', 'filename': '161909900141-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-4-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 102900, 'archive_sha256': 'afe2036ca3847e4f67a64f605c7c05de1db131fbb2e5c37abdd248a8f3e83a53', 'raw_sha256': 'bed3f37c7838965259639fb6c3fe77d778f0016e60b29f7486685092791ce3de', 'source_sha256': 'f000e91a33eeb9d941018ddc75f440a141e4049886d29006b51e3cd1495ab542', 'audit_sha256': '6dad2add51142f44a7e67040a722365b19e2763ed671e3a9442438d42514358a', 'exact_count': 4}, {'stage': 5, 'stem': 'TheActualFreePrivateStackKernelMapsInjectivelyToItsTrueOriginalPostPrivateSenderSubspaceAndNeverLosesAnySurvivingDirectionDec28', 'commit': 'e1fc8792fd89899b8847304f695283d9d09b3163', 'filename': '161909900141-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-5-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 101920, 'archive_sha256': 'cae8cb5639fa35e8ef7b838254fc01d27c3648133b8815abb5b6ada1674b3276', 'raw_sha256': '8011738db2fb74aa67e3a7273baefd83ae4791401bd68ef6234e4fed38bc8fcd', 'source_sha256': '0a36d423afabf0749bba69ab6b725106b4f2be347f72d1f36578c07671fe561e', 'audit_sha256': 'b748ac8c82f6992d6920dd0866f14a3977915d02166436b12837fcfde72baacb', 'exact_count': 3}]
for pin in accepted_v112:
 z=base64.b64decode(b''.join(get(pin['commit'],ROOT+'Returns/'+pin['filename']).split()),validate=True);assert len(z)==pin['bytes'] and H(z)==pin['archive_sha256'];fs=unpack(z);assert len(fs)-1==12
 old=pin['stem'];assert order[pin['stage']-1]==old
 assert H(fs[old+'.olean'])==pin['raw_sha256'] and H(fs[old+'.lean'])==pin['source_sha256'] and H(fs[old+'.audit.lean'])==pin['audit_sha256']
 assert fs[old+'.lean']==(pos/(old+'.lean')).read_bytes() and fs[old+'.audit.lean']==(pos/(old+'.audit.lean')).read_bytes() and fs[old+'.types-axioms-names.json']==(pos/(old+'.types-axioms-names.json')).read_bytes()
 rec=json.loads(fs[old+'-EXACT-TYPES-AXIOMS.json']);assert rec['exact_type_examples']==pin['exact_count'] and len(rec['axioms'])==pin['exact_count'] and all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in rec['axioms'].values())
 for k in ('STRICT','TYPE-AXIOMS','INDEPENDENT-K'):assert b'Exit status: 0' in fs[old+'-'+k+'.log']
 for name,data in fs.items():
  if name.startswith(old):(w/'results'/name).write_bytes(data)
 print('REUSED_ACTUAL_V112_STAGE_RAW_NO_PREVIOUS_PROOF_REPLAY',pin['stage'],pin['raw_sha256'],flush=True)
(w/'results'/'REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGES-2-5.json').write_text(json.dumps({'verified_original_stages2_to_5':accepted_v112,'strict_or_kernel_replay_again':False},indent=2)+'\n')
# Real v116 Stage6 already strict/type/std3 and independent K.
pin6={'stage': 6, 'stem': 'AtAnActualFullFreePrivateRawWithAllRankTestsEveryTrueCutReceiverAndSurvivingPhysicalSenderIsRecoveredWithNoExtraGeometryDec28', 'commit': '76abf0d1796918ec3863cb2e0df6754cf55526f0', 'filename': '161920180010-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-6-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 122076, 'archive_sha256': '39ba3fa35b1d4b1325b92dbd11622da4473e2570427ef6d9761aa4d475aa112f', 'raw_sha256': 'cc2d17c40e36020848be9ba4eaf9ab633083fad3e59880b06c40c6e298578cd8', 'source_sha256': 'a2ffeac00dcab1b89de07b96ae7ba5fc845d0f05c7bc4537dd63273f3b2b726a', 'audit_sha256': '6ee37b1f4b25dcdb026b4b184f21360f392e7ad98b809875a004926997d344ce', 'exact_count': 3}
z6=base64.b64decode(b''.join(get(pin6['commit'],ROOT+'Returns/'+pin6['filename']).split()),validate=True);assert len(z6)==pin6['bytes'] and H(z6)==pin6['archive_sha256'];fs6=unpack(z6);assert len(fs6)-1==13
m6=pin6['stem'];assert order[5]==m6
assert H(fs6[m6+'.olean'])==pin6['raw_sha256'] and H(fs6[m6+'.lean'])==pin6['source_sha256'] and H(fs6[m6+'.audit.lean'])==pin6['audit_sha256']
assert fs6[m6+'.lean']==(pos/(m6+'.lean')).read_bytes() and fs6[m6+'.audit.lean']==(pos/(m6+'.audit.lean')).read_bytes() and fs6[m6+'.types-axioms-names.json']==(pos/(m6+'.types-axioms-names.json')).read_bytes()
rec6=json.loads(fs6[m6+'-EXACT-TYPES-AXIOMS.json']);assert rec6['exact_type_examples']==pin6['exact_count'] and len(rec6['axioms'])==pin6['exact_count'] and all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in rec6['axioms'].values())
for k6 in ('STRICT','TYPE-AXIOMS','INDEPENDENT-K'):assert b'Exit status: 0' in fs6[m6+'-'+k6+'.log']
for name6,data6 in fs6.items():
 if name6.startswith(m6):(w/'results'/name6).write_bytes(data6)
(w/'results'/'REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-6.json').write_text(json.dumps({'verified_original_stage6':pin6,'prior_exact_type_std3_K':rec6,'strict_or_kernel_replay_again':False},indent=2)+'\n')
print('REUSED_ACTUAL_V116_STAGE6_RAW_NO_PREVIOUS_PROOF_REPLAY',pin6['raw_sha256'],flush=True)
# Actual v120 Stage7 all strict/type/std3/independent K accepted.
pin7={'stage': 7, 'stem': 'TheGenuineSameRawFullFreePrivateSourcePaysAllInitialPrivateSharedAndPostPrivateRankBillsBeforeSpectrumDec28', 'commit': '5d0e668c70b0f181c5bccc8f51a199a8504806fd', 'filename': '161934799158-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-7-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'bytes': 117980, 'archive_sha256': 'b577dc7cbc231d51cc26d107f78564d03acadca905cdf5936c09373f3b3c3a1d', 'raw_sha256': '2a74c48ea916485d23304e9ceeaa01a1125e3ee7706ac4941d39e3d811af5450', 'source_sha256': 'cd615e23ebb78045e7953d3a4a9c1524029f7320c6485fbdab216fcf303c106f', 'audit_sha256': '94d78e7ce5559788d46dbd095db5a7ba35597f0c177dc6d9739eefb562bb2702', 'exact_count': 1}
z7=base64.b64decode(b''.join(get(pin7['commit'],ROOT+'Returns/'+pin7['filename']).split()),validate=True);assert len(z7)==pin7['bytes'] and H(z7)==pin7['archive_sha256'];fs7=unpack(z7);assert len(fs7)-1==14
m7=pin7['stem'];assert order[6]==m7
assert H(fs7[m7+'.olean'])==pin7['raw_sha256'] and H(fs7[m7+'.lean'])==pin7['source_sha256'] and H(fs7[m7+'.audit.lean'])==pin7['audit_sha256']
assert fs7[m7+'.lean']==(pos/(m7+'.lean')).read_bytes() and fs7[m7+'.audit.lean']==(pos/(m7+'.audit.lean')).read_bytes() and fs7[m7+'.types-axioms-names.json']==(pos/(m7+'.types-axioms-names.json')).read_bytes()
rec7=json.loads(fs7[m7+'-EXACT-TYPES-AXIOMS.json']);assert rec7['exact_type_examples']==pin7['exact_count'] and len(rec7['axioms'])==pin7['exact_count'] and all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in rec7['axioms'].values())
for k7 in ('STRICT','TYPE-AXIOMS','INDEPENDENT-K'):assert b'Exit status: 0' in fs7[m7+'-'+k7+'.log']
for name7,data7 in fs7.items():
 if name7.startswith(m7):(w/'results'/name7).write_bytes(data7)
(w/'results'/'REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-7.json').write_text(json.dumps({'verified_original_stage7':pin7,'prior_exact_type_std3_K':rec7,'strict_or_kernel_replay_again':False},indent=2)+'\n')
print('REUSED_ACTUAL_V120_STAGE7_RAW_NO_PREVIOUS_PROOF_REPLAY',pin7['raw_sha256'],flush=True)
(w/'results'/'POSITIVE-FREE-FIRST-SEVEN-ORIGINAL-SOURCE-ESCROW-AND-EXACT-PZERO-PARENT-PINS.json').write_text(json.dumps({'fixed_escrow_git':'2504a65c248b08cc07659aa8be64af75f226e92e','fixed_escrow_path':escrow_path,'fixed_escrow_sha256':H(b),'old_actual_raw_carriers':old_carriers,'final_pzero_physical_parents':accepted_tail,'source_pins':srcpins,'stages_to_prove':order[:7],'remaining_positive_common_required':order[7:],'no_prior_replay':True},indent=2)+'\n')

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
cd "$R"
printf '%s  %s\n%s\n%s\n' "$script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
cp "$W/pinned-index.json" exact-donor-and-standard-index.json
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
return_positive() {
 local m="$1" stage="$2" status="$3" d="$W/returned-positive-free-$2-$3" outname artifact
 mkdir "$d"
 cp "$m.olean" "$m.lean" "$m.audit.lean" "$m.types-axioms-names.json" "$m-STRICT.log" CAPSULE-PIN.txt POSITIVE-FREE-FIRST-SEVEN-ORIGINAL-SOURCE-ESCROW-AND-EXACT-PZERO-PARENT-PINS.json standard-facets.log REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-FIRST-STAGE-1.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGES-2-5.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-6.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-7.json REUSED-ACTUAL-SELECTED-P1-STAGE8.json STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json "$d/"
 for x in "$m-TYPE-AXIOMS.log" "$m-INDEPENDENT-K.log" "$m-EXACT-TYPES-AXIOMS.json";do if [[ -f "$x" ]];then cp "$x" "$d/";fi;done
 if [[ "$status" == ACCEPTED ]];then
   outname="H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-$stage-Exact-Types-And-Independent-K-Dec28.tar.xz"
 else
   printf '%s\n' "UNACCEPTED exact candidate: $status. Original source and raw preserved; not counted." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
   outname="H3-UNACCEPTED-CANDIDATE-Free-Positive-Private-Original-Physical-First-Stage-$stage-Pending-$status-Dec28.tar.xz"
 fi
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r x;do sha256sum "$x";done > "$W/positive-stage-sums-$stage";cp "$W/positive-stage-sums-$stage" SHA256SUMS
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
stage=0
while IFS= read -r m;do
 stage=$((stage+1))
 if [[ "$stage" -le 7 ]];then
   [[ -s "$m.olean" && -s "$m-EXACT-TYPES-AXIOMS.json" ]]
   echo "SKIP_ALREADY_ACCEPTED_V109_V112_V116_V120_POSITIVE_STAGE_$stage $m"
   continue
 fi
 cp "$CAP/positive-sources/$m.lean" "$CAP/positive-sources/$m.audit.lean" "$CAP/positive-sources/$m.types-axioms-names.json" .
 if ! /usr/bin/time -v timeout 330 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m-STRICT.log" 2>&1;then tail -140 "$m-STRICT.log";exit 81;fi
 if ! /usr/bin/time -v timeout 360 "$fixed_bin/leanchecker" -v "$m" > "$m-INDEPENDENT-K.log" 2>&1;then tail -140 "$m-INDEPENDENT-K.log";return_positive "$m" "$stage" K;exit 82;fi
 grep -F "replaying $m" "$m-INDEPENDENT-K.log"
 if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "$m.audit.lean" > "$m-TYPE-AXIOMS.log" 2>&1;then tail -140 "$m-TYPE-AXIOMS.log";return_positive "$m" "$stage" TYPE-AXIOMS;exit 83;fi
 if ! python3 - "$m" <<'POSITIVEAUDIT'
import re,json,sys
from pathlib import Path
m=sys.argv[1];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
names=json.loads(Path(m+'.types-axioms-names.json').read_text())
audit=Path(m+'.audit.lean').read_text()
assert re.findall(r'^#print axioms (\w+)',audit,re.M)==names and len(re.findall(r'^example\b',audit,re.M))==len(names)
want={'RectangularH3.Gale.Actual6110.'+n for n in names};found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 x=[z.strip() for z in a.split(',') if z.strip()];assert n not in found and set(x)<={'propext','Classical.choice','Quot.sound'};found[n]=x
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want,(found,want)
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':len(names),'axioms':found,'official_effect':'none; positive-private first physical source, common all-r integer supplier separate'},indent=2)+'\n')
POSITIVEAUDIT
 then return_positive "$m" "$stage" TYPE-AXIOMS-RECEIPT;exit 84;fi
 return_positive "$m" "$stage" ACCEPTED
done < "$CAP/positive-sources/FIRST-SEVEN-TOPOLOGICAL-MODULES.txt"
[[ "$stage" == 7 ]]

# Append-only Stage8 optional transport. The preceding exact first7 source,
# standard checkout, original proof/audit loop and all artifacts are identical.
[[ "$stage" == 7 ]]
python3 - "$W" <<'P1_RESTORE_ACTUAL_ONLY'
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
ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'

pin={'original_run': 52357301204, 'actual_job': 161940021604, 'archive_name': 'H3-Actual-Selected-Original-Common-Positive-Private-P1-Bank-On-Free-First-Seven-Exact-Types-And-Independent-K-Dec29.tar.xz', 'archive_bytes': 745264, 'archive_sha256': '97651946c78783d705305f99c75ca1e2c496f47872031d87e601c3703bb680c1', 'inner_sha256_rows': 17, 'selected_raw_name': 'SelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29.olean', 'selected_raw_bytes': 2820312, 'selected_raw_sha256': '4c0395454c24913f20c50ec91c09d72adf5ac7f7f1dc5551e0c5a52d3d72c81f', 'selected_original_checked_terms': 51, 'actual_exact_type_count': 3, 'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'library_id': 'libfile_fde3_f-11913508bc3481919d821837fd31385f_d793ecd50af08191a0a41d7e23b43661', 'parts': [{'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161940021604-H3-Actual-Selected-Original-Common-Positive-Private-P1-Bank-On-Free-First-Seven-Exact-Types-And-Independent-K-Dec29.tar.xz.part000.b64.txt', 'decoded_bytes': 373500, 'decoded_sha256': 'a3e32e1d1adf6d781ffdd2f5d70168259be377ea49860b15be42fe8f9deb6cf5', 'text_bytes': 498166, 'text_sha256': 'f485c5166abf4adc1542b02cb2d80a798221b4506e04b13c48184511ffb8eb42'}, {'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161940021604-H3-Actual-Selected-Original-Common-Positive-Private-P1-Bank-On-Free-First-Seven-Exact-Types-And-Independent-K-Dec29.tar.xz.part001.b64.txt', 'decoded_bytes': 371764, 'decoded_sha256': '2539e995c69711ba64cab737a6fe987a849a1d7894e6ad4710b540420c3a1ee6', 'text_bytes': 495854, 'text_sha256': '861b9040ef904b479f404c2420bb0e7e63b55177ed9003af8f2a5ad401f1b826'}], 'reconstruction': 'Base64-decode each fixed part after stripping whitespace, validate each decoded SHA/size, concatenate in order, then validate aggregate SHA/size and all 17 inner receipts.', 'actual_selector_direct_header_imports': ['ActualAnyFiniteFreeAndPrivateReceiverOwnerCutsAreOneOriginalAnchorArrayAndAnyOpenGoodNativeChartMeetsTheWholeOriginalSpectralRosterDec28', 'Mathlib.Algebra.BigOperators.Field', 'Mathlib.Algebra.BigOperators.Fin', 'Mathlib.Algebra.Field.ZMod', 'Mathlib.Algebra.MvPolynomial.Funext', 'Mathlib.Algebra.Order.Floor.Div', 'Mathlib.Algebra.Polynomial.Roots', 'Mathlib.Analysis.Complex.Basic', 'Mathlib.Analysis.Complex.Cardinality', 'Mathlib.Analysis.Complex.Polynomial.Basic', 'Mathlib.Analysis.Normed.Module.FiniteDimension', 'Mathlib.Analysis.Normed.Module.RCLike.Basic', 'Mathlib.Combinatorics.Hall.Finite', 'Mathlib.Combinatorics.Nullstellensatz', 'Mathlib.Data.Complex.Basic', 'Mathlib.Data.Finset.Lattice.Fold', 'Mathlib.Data.Matrix.Block', 'Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra', 'Mathlib.FieldTheory.IntermediateField.Adjoin.Basic', 'Mathlib.FieldTheory.IntermediateField.Adjoin.Defs', 'Mathlib.LinearAlgebra.Charpoly.ToMatrix', 'Mathlib.LinearAlgebra.Dimension.Constructions', 'Mathlib.LinearAlgebra.Dimension.Finrank', 'Mathlib.LinearAlgebra.Dimension.Free', 'Mathlib.LinearAlgebra.Dimension.StrongRankCondition', 'Mathlib.LinearAlgebra.Dual.Lemmas', 'Mathlib.LinearAlgebra.Eigenspace.Charpoly', 'Mathlib.LinearAlgebra.FiniteDimensional.Lemmas', 'Mathlib.LinearAlgebra.Finsupp.LinearCombination', 'Mathlib.LinearAlgebra.LinearIndependent.Basic', 'Mathlib.LinearAlgebra.Matrix.Adjugate', 'Mathlib.LinearAlgebra.Matrix.NonsingularInverse', 'Mathlib.LinearAlgebra.Matrix.Rank', 'Mathlib.LinearAlgebra.Matrix.ToLin', 'Mathlib.LinearAlgebra.Span.Basic', 'Mathlib.LinearAlgebra.StdBasis', 'Mathlib.LinearAlgebra.Vandermonde', 'Mathlib.Logic.Equiv.Set', 'Mathlib.RingTheory.AlgebraicIndependent.Basic', 'Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis', 'Mathlib.RingTheory.Polynomial.Resultant.Basic', 'Mathlib.Tactic.Linarith', 'Mathlib.Tactic.Ring', 'Mathlib.Topology.Instances.Matrix', 'TheGenuineSameRawFullFreePrivateSourcePaysAllInitialPrivateSharedAndPostPrivateRankBillsBeforeSpectrumDec28'], 'immutable_git_commit': 'f0d62a2b30bcb2353e48d0a7667db391af1b72f9'}
sel=pathlib.Path(pin['selected_raw_name']).stem
partby=[]
for q in pin['parts']:
 b=get(pin['immutable_git_commit'],q['path'])
 assert len(b)==q['text_bytes'] and H(b)==q['text_sha256'],q['path']
 z=base64.b64decode(b''.join(b.split()),validate=True)
 assert len(z)==q['decoded_bytes'] and H(z)==q['decoded_sha256'],q['path']
 partby.append(z)
z=b''.join(partby);assert len(z)==pin['archive_bytes'] and H(z)==pin['archive_sha256']
fs=unpack(z);assert len(fs)-1==17
raw=fs[pin['selected_raw_name']];assert len(raw)==pin['selected_raw_bytes'] and H(raw)==pin['selected_raw_sha256']
assert len(json.loads(fs['ACTUAL-15-EXACT-ORIGINAL-RAW-SHA.json']))==15
assert H(fs['SelectActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29.lean'])=='3e35cd42034ce5f7e9c7ae3da0e56d7b6c4f294cc946f18ac79e71a7bb9f02b2'
assert H(fs['AuditSelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29.lean'])=='36ab6256a4eea407ed2e39bdfad1d9eb64648778d555d7fa8028993f1564105d'
for tag in ['REPLAY','INDEPENDENT-K','EXACT-TYPE-AXIOMS']:
 assert b'Exit status: 0' in fs[sel+'-'+tag+'.log']
assert b'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE 51' in fs[sel+'-REPLAY.log'] and b'ORIGINAL_REQUIRED 666 ADDED 51 EXACT_BASE_COMPARED 16' in fs[sel+'-REPLAY.log']
assert b'replaying '+sel.encode() in fs[sel+'-INDEPENDENT-K.log']
assert fs['stage8-standard-facets-after-exact-P1.log'].strip()==b'EXACT_FIXED_STANDARD_RUNTIME_MODULES 4441 PRESENT_FACETS 26646 ABSENT_FACETS 0'
assert len(fs[sel+'.olean.selected.tsv'].splitlines())==51 and len(fs[sel+'.olean.compared.tsv'].splitlines())==16 and len(fs[sel+'.olean.physically-read.txt'].splitlines())==22
rec=json.loads(fs['P1-SELECTED-EXACT-TYPES-AXIOMS.json'])
prefix='RectangularH3.Gale.GenuineDedicatedOriginalRadoDec28.'
checks={prefix+x for x in ['original_unrounded_sender_before_any_dedicated_receiver_has_its_full_d_minus_s_dimension_on_the_one_true_fullspark_bank_dec28','the_original_paper_mark_cap_gives_a_single_true_original_roster_for_the_sender_every_private_and_one_additional_owner_without_padding_dec28']}
ex=prefix+'both_accepted_fullspark_preland_charts_only_need_the_actual_paper_arithmetic_to_pay_all_private_rows_and_the_true_shared_fourteen_dec28'
assert rec['actual_exact_types']==3 and set(rec['exact_full_typed_checks'])==checks and rec['exact_explicit_example']==ex and set(rec['axioms'])==checks|{ex}
assert all(set(a)=={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
p1=cap/'p1-actual-donors';p1.mkdir(exist_ok=False);R=w/'results'
parents=set(pin['actual_selector_direct_header_imports'])
known_std=set((cap/'PHYSICAL-ALL-4441-STANDARD-MODULES.txt').read_text().splitlines())
assert all(n in known_std for n in parents if n.startswith('Mathlib.'))
for st in (cap/'positive-sources'/'FIRST-SEVEN-TOPOLOGICAL-MODULES.txt').read_text().splitlines():
 assert (R/(st+'.olean')).is_file()
 assert all('Exit status: 0' in (R/(st+'-'+k+'.log')).read_text() for k in ('STRICT','TYPE-AXIOMS','INDEPENDENT-K'))
for n in parents-known_std:assert (R/(n+'.olean')).is_file(),n
assert not (R/pin['selected_raw_name']).exists()
(R/pin['selected_raw_name']).write_bytes(raw)
(p1/'actual-v122-selected-original-verification').mkdir()
for n,b in fs.items():(p1/'actual-v122-selected-original-verification'/n).write_bytes(b)
embedded={'ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28.lean': 'aW1wb3J0IFRoZUdlbnVpbmVTYW1lUmF3RnVsbEZyZWVQcml2YXRlU291cmNlUGF5c0FsbEluaXRpYWxQcml2YXRlU2hhcmVkQW5kUG9zdFByaXZhdGVSYW5rQmlsbHNCZWZvcmVTcGVjdHJ1bURlYzI4CmltcG9ydCBBY3R1YWxBbnlGaW5pdGVGcmVlQW5kUHJpdmF0ZVJlY2VpdmVyT3duZXJDdXRzQXJlT25lT3JpZ2luYWxBbmNob3JBcnJheUFuZEFueU9wZW5Hb29kTmF0aXZlQ2hhcnRNZWV0c1RoZVdob2xlT3JpZ2luYWxTcGVjdHJhbFJvc3RlckRlYzI4CmltcG9ydCBTZWxlY3RlZEFjdHVhbENvbW1vblBvc2l0aXZlUHJpdmF0ZUJhbmtSb290c09uRXhhY3RGcmVlRmlyc3RTZXZlbkRlYzI5CgpuYW1lc3BhY2UgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAKb3BlbiBNYXRyaXggTXZQb2x5bm9taWFsIE1vZHVsZSBMaW5lYXJNYXAgU3VibW9kdWxlIFNldApvcGVuIHNjb3BlZCBCaWdPcGVyYXRvcnMgQ2xhc3NpY2FsCnNldF9vcHRpb24gYXV0b0ltcGxpY2l0IGZhbHNlCm5vbmNvbXB1dGFibGUgc2VjdGlvbgoKLy0tIEZ1bGwtd2lkdGggcG9zaXRpdmUtZnJlZSBjaGFydCBhbmQgYSBwb3NpdGl2ZSBwcml2YXRlIGNvdW50IHdpdGggYQpnZW51aW5lIGFkZGl0aW9uYWwgc2hhcmVkIHJlY2VpdmVyLiBUaGUgZW50aXJlIG9yaWdpbmFsIGxvY2FsIG93bmVyCnJvc3RlciBpcyBjaG9zZW4gb25jZSBmcm9tIHRoZSBhY3R1YWwgNjExMCBmcmVlIGdyYXBoOyB0aGVuIFJhZG8gY3V0cwphbGwgcHJpdmF0ZSByb3dzIGFuZCB0aGUgb25lIHJlYWwgYWRkaXRpb25hbCByZWNlaXZlciB0b2dldGhlciB3aXRoCnRoZSBleGFjdCBVJyByYW5rIGFuZCB0aGUgc3Vydml2aW5nICgxNCkuIEFsbCBvZiB0aG9zZSBzYW1lIGNob3NlbgpwbGFuZXMgYmVjb21lIHRoZSBvbmUgdHJ1ZSBhbmNob3IvZnJlZSByYXcgdGFibGUuIEluIHBhcnRpY3VsYXIgdGhpcwppcyBub3QgYSBzdXBwbHktb3JhY2xlIGh5cG90aGVzaXMgaW4gdGhlIGZpbmFsIGJlZm9yZS1zcGVjdHJ1bSByYW5rCndpdG5lc3MsIGFuZCBkb2VzIG5vdCByZXF1aXJlIGFuIG9sZCBuYXRpdmUgbm9ucGF5bWVudCBndWFyZC4gLS8KdGhlb3JlbSBhY3R1YWxfZnJlZV9uYXRpdmVfcG9zaXRpdmVfcHJpdmF0ZV9wcmVsYW5kX2hhc190aGVfdHJ1ZV9vcmlnaW5hbF9hbGxfYW5kX3N0YWNrZWRfcmFua190ZXN0c19vbl9vbmVfcmF3X2Zvcl9lYWNoX2pvaW50X29yaWdpbmFsX3Jvc3Rlcl9kZWMyOAogICAge0IgdSBmIEUgZCBtIHAgczrihJV9KGhlOkU9MiooQisxKStmKShkaW06Qj1kK3UpCiAgICAob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKGRwOjLiiaRkKSh1cDoy4omkdSkobWFzczpFPW0qZCtzKShwb3M6MDxzKShzZDpzPGQpKGZpbGw6c+KJpG0pCiAgICAoYWZmb3JkOnAqc+KJpGQtcykoZml0OmQtcy1wKnPiiaRtLXMrMSk6CiAgICDiiIN2OkZpbiAoQisxKeKGkuKEgixGdW5jdGlvbi5JbmplY3RpdmUgdiDiiKcgRnVuY3Rpb24uSW5qZWN0aXZlIChmdW4gaT0+diBpXjIpIOKIpwogICAgICDiiIBsYWI6KEZpbiAobSsxKeKKlShGaW4gKHArMSnDl0ZpbiBtKSnihqpGaW4gKEIrMSksCiAgICAgIOKIg3JhdzpVMkN1dFJhdzEzMTQgQiB1IGbihpLihIIsCiAgICAgICAgbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpCiAgICAgICAgIChmdW4gaT0+bGFiICguaW5sIGkpKSAoZnVuIGggaT0+bGFiICguaW5yIChoLmNhc3RTdWNjLGkpKSkgKGZ1biBpPT5sYWIgKC5pbnIgKEZpbi5sYXN0IHAsaSkpKSB2IChkLXMtcCpzKSByYXc6PWJ5CiAgY2xhc3NpY2FsCiAgb2J0YWluIOKfqHYsZnJlZSxodixodjIsdyxpbnNpZGUsbGl2ZeKfqTo9YWN0dWFsX2Z1bGxfd2lkdGhfZnJlZV9iYW5rX2JlZm9yZV9hbnlfcHplcm9fcm9zdGVyX293bnNfdGhlX3NhbWVfYWxsX29yaWdpbmFsX293bmVyX3Nsb3RzX2RlYzI4IGhlIG9yZAogIGhhdmUgbGl2ZSc64oiAbixu4omkZmlucmFuayDihIIgKEZpbiBF4oaS4oSCKeKGkuKIgGU6RmluIG7ihqpGaW4gKEIrMSnDl0ZpbiBCLExpbmVhckluZGVwZW5kZW50IOKEgiAod+KImGUpOj1ieQogICAgaW50cm8gbiBib3VuZCBlCiAgICBhcHBseSBsaXZlIG4gXyBlCiAgICBzaW1wYSBvbmx5IFtNb2R1bGUuZmlucmFua19waSxGaW50eXBlLmNhcmRfZmluXSB1c2luZyBib3VuZAogIHJlZmluZSDin6h2LGh2LGh2Miw/X+KfqQogIGludHJvIGxhYgogIGxldCBzbmQgKGk6RmluIChtKzEpKTo9bGFiICguaW5sIGkpCiAgbGV0IHBycyAoaDpGaW4gcCkgKGo6RmluIG0pOj1sYWIgKC5pbnIgKGguY2FzdFN1Y2MsaikpCiAgbGV0IGV4dHJhIChqOkZpbiBtKTo9bGFiICguaW5yIChGaW4ubGFzdCBwLGopKQogIGxldCBvd246RmluIChtKzEp4oaqRmluIChCKzEpOj3in6hzbmQsZnVuIF8gXyBoPT5TdW0uaW5sLmluaiAobGFiLmluamVjdGl2ZSBoKeKfqQogIGhhdmUgZGg6ZOKJpEI6PWJ5IG9tZWdhCiAgbGV0IGZpcnN0OkZpbiAobSsxKTo9KEZpbi5sYXN0IG0pLnN1Y2NBYm92ZSAoKEZpbi5jYXN0TEVFbWIgKHNob3cgMeKJpG0gYnkgb21lZ2EpKSAoMDpGaW4gMSkpCiAgaGF2ZSBmaXJzdDA6Zmlyc3Q9MDo9YWN0dWFsRnJlZU5hdGl2ZURlc2lnbmF0ZWRPcmlnaW5hbEZpcnN0U2VuZGVyRnJvbURlbGV0aW5nVGhlTGFzdExhYmVsSXNaZXJvRGVjMjggKGJ5IG9tZWdhKQogIGxldCBBIChpOkZpbiAobSsxKSkgKGo6RmluIGQpOkZpbiBF4oaS4oSCOj13IChzbmQgaSxGaW4uY2FzdExFRW1iIGRoIGopCiAgbGV0IFU6U3VibW9kdWxlIOKEgiAoRmluIChtKzEp4oaSRmluIEXihpLihIIpOj0KICAgIFN1Ym1vZHVsZS5waSBTZXQudW5pdiAoZnVuIGk9PnNwYW4g4oSCIChTZXQucmFuZ2UgKEEgaSkpKeKKkwogICAgICAo4oiRaTpGaW4gKG0rMSksKExpbmVhck1hcC5wcm9qIGk6KEZpbiAobSsxKeKGkkZpbiBF4oaS4oSCKeKGkuKCl1vihIJdKEZpbiBF4oaS4oSCKSkpLmtlcgogIG9idGFpbiDin6h6LG1kLFUnLGVxVSxkaW1VLHBheeKfqTo9CiAgICBSZWN0YW5ndWxhckgzLkdhbGUuR2VudWluZURlZGljYXRlZE9yaWdpbmFsUmFkb0RlYzI4LmJvdGhfYWNjZXB0ZWRfZnVsbHNwYXJrX3ByZWxhbmRfY2hhcnRzX29ubHlfbmVlZF90aGVfYWN0dWFsX3BhcGVyX2FyaXRobWV0aWNfdG9fcGF5X2FsbF9wcml2YXRlX3Jvd3NfYW5kX3RoZV90cnVlX3NoYXJlZF9mb3VydGVlbl9kZWMyOAogICAgICBkaW0gZHAgdXAgbWFzcyBwb3Mgc2QgZmlsbCBhZmZvcmQgZml0IGxhYiB3IGxpdmUnCiAgbGV0IEMgKHk6RmluIChwKzEpKSAocTpGaW4gbcOXRmluIGQpOkZpbiBF4oaS4oSCOj3iiJFqOkZpbiBCLHogeSAocSxqKSDigKIgdyAobGFiICguaW5yICh5LHEuMSkpLGopCiAgbGV0IEsgKGk6RmluIChtKzEp4oqVKEZpbiAocCsxKcOXRmluIG0pKTpTdWJtb2R1bGUg4oSCIChGaW4gReKGkuKEgik6PQogICAgc3BhbiDihIIgKFNldC5yYW5nZSAoU3VtLmVsaW0gQSAoZnVuIHEgaj0+QyBxLjEgKHEuMixqKSkgaSkpCiAgaGF2ZSBtZW1TIChpOkZpbiAobSsxKSk6SyAoLmlubCBpKeKJpChuYXRpdmVGcmVlRnVsbFdpZHRoT3duZXJSZWFkRGVjMjggb3JkIHYgZnJlZSAobGFiICguaW5sIGkpKSkucmFuZ2U6PWJ5CiAgICBhcHBseSBzcGFuX2xlLm1wcgogICAgcmludHJvIF8g4p+oaixyZmzin6kKICAgIGV4YWN0IGluc2lkZSAobGFiICguaW5sIGkpLEZpbi5jYXN0TEVFbWIgZGggaikKICBoYXZlIG1lbVIgKHk6RmluIChwKzEpKSAoaTpGaW4gbSk6SyAoLmluciAoeSxpKSniiaQobmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiAoLmluciAoeSxpKSkpKS5yYW5nZTo9YnkKICAgIGFwcGx5IHNwYW5fbGUubXByCiAgICByaW50cm8gXyDin6hqLHJmbOKfqQogICAgbGV0IEQ6U3VibW9kdWxlIOKEgiAoRmluIEXihpLihIIpOj0obmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiAoLmluciAoeSxpKSkpKS5yYW5nZQogICAgY2hhbmdlICjiiJFrOkZpbiBCLHogeSAoKGksaiksaykg4oCiIHcgKGxhYiAoLmluciAoeSxpKSksaykp4oiIRAogICAgZXhhY3QgU3VibW9kdWxlLnN1bV9tZW0gRCAoZnVuIGsgXz0+RC5zbXVsX21lbSAoeiB5ICgoaSxqKSxrKSkgKGluc2lkZSAobGFiICguaW5yICh5LGkpKSxrKSkpCiAgaGF2ZSBzdWIgKGk6RmluIChtKzEp4oqVKEZpbiAocCsxKcOXRmluIG0pKTpLIGniiaQobmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiBpKSkucmFuZ2U6PWJ5CiAgICByY2FzZXMgaSB3aXRoIGF84p+oeSxp4p+pCiAgICDCtyBleGFjdCBtZW1TIGEKICAgIMK3IGV4YWN0IG1lbVIgeSBpCiAgaGF2ZSBkaW1zUyAoaTpGaW4gKG0rMSkpOmZpbnJhbmsg4oSCIChLICguaW5sIGkpKT1kOj1ieQogICAgbGV0IGU6RmluIGTihqpGaW4gKEIrMSnDl0ZpbiBCOj3in6hmdW4gaj0+KHNuZCBpLEZpbi5jYXN0TEVFbWIgZGggaiksZnVuIF8gXyBoPT4oRmluLmNhc3RMRUVtYiBkaCkuaW5qZWN0aXZlIChjb25nckFyZyBQcm9kLnNuZCBoKeKfqQogICAgaGF2ZSBpbmQ6TGluZWFySW5kZXBlbmRlbnQg4oSCIChBIGkpOj1saXZlIGQgKGJ5IG9tZWdhKSBlCiAgICBzaW1wYSBvbmx5IFtGaW50eXBlLmNhcmRfZmluXSB1c2luZyBmaW5yYW5rX3NwYW5fZXFfY2FyZCBpbmQKICBoYXZlIGRpbXNSICh5OkZpbiAocCsxKSkgKGk6RmluIG0pOmZpbnJhbmsg4oSCIChLICguaW5yICh5LGkpKSk9ZDo9YnkKICAgIGhhdmUgaW5kOkxpbmVhckluZGVwZW5kZW50IOKEgiAoQyB5KTo9bGluZWFySW5kZXBlbmRlbnRfaWZmX2NhcmRfZXFfZmlucmFua19zcGFuLm1wcgogICAgICAoYnkgc2ltcGEgb25seSBbRmludHlwZS5jYXJkX3Byb2QsRmludHlwZS5jYXJkX2ZpbixTZXQuZmlucmFua10gdXNpbmcgKG1kIHkpLnN5bW0pCiAgICBoYXZlIGxpOkxpbmVhckluZGVwZW5kZW50IOKEgiAoZnVuIGo6RmluIGQ9PkMgeSAoaSxqKSk6PWluZC5jb21wIChmdW4gaj0+KGksaikpIChmdW4gXyBfIGg9PmNvbmdyQXJnIFByb2Quc25kIGgpCiAgICBzaW1wYSBvbmx5IFtGaW50eXBlLmNhcmRfZmluXSB1c2luZyBmaW5yYW5rX3NwYW5fZXFfY2FyZCBsaQogIGhhdmUgZGltcyAoaTpGaW4gKG0rMSniipUoRmluIChwKzEpw5dGaW4gbSkpOmZpbnJhbmsg4oSCIChLIGkpPWQ6PWJ5CiAgICByY2FzZXMgaSB3aXRoIGF84p+oeSxp4p+pCiAgICDCtyBleGFjdCBkaW1zUyBhCiAgICDCtyBleGFjdCBkaW1zUiB5IGkKICBvYnRhaW4g4p+ocmF3LF8sb250byxzYW1l4p+pOj1uYXRpdmVGcmVlQWxsQWN0dWFsQ2hvc2VuUHJpdmF0ZUFuZFNoYXJlZE93bmVyQ3V0c0hhdmVPbmVPcmlnaW5hbFJhd0FuZEV4YWN0bHlUaGVpclBoeXNpY2FsUG9sYXJEZWMyOAogICAgICBkaW0gb3JkIHYgZnJlZSBsYWIgSyBzdWIgZGltcwogIHJlZmluZSDin6hyYXcsP1/in6kKICBoYXZlIHNlbmRFcTpGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiAobSsxKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChzbmQgaSkpPQogICAgICBzcGFuIOKEgiAoU2V0LnJhbmdlIChmdW4gcTpGaW4gKG0rMSnDl0ZpbiBkPT5BIHEuMSBxLjIpKTo9YnkKICAgIGNoYW5nZSBGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiAobSsxKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChsYWIgKC5pbmwgaSkpKT1fCiAgICBzaW1wX3J3IFtzYW1lXQogICAgZXhhY3Qgb3JpZ2luYWxGdWxsRmluUm9zdGVyU3VwRXhhY3RseVRoZUFjY2VwdGVkSW5kZXhlZFJlY3RhbmdsZVNwYW5EZWMyOCBBCiAgaGF2ZSByZWN2RXEgKHk6RmluIChwKzEpKTpGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGxhYiAoLmluciAoeSxpKSkpKT0KICAgICAgc3BhbiDihIIgKFNldC5yYW5nZSAoQyB5KSk6PWJ5CiAgICBzaW1wX3J3IFtzYW1lXQogICAgZXhhY3Qgb3JpZ2luYWxGdWxsRmluUm9zdGVyU3VwRXhhY3RseVRoZUFjY2VwdGVkSW5kZXhlZFJlY3RhbmdsZVNwYW5EZWMyOCAoZnVuIGkgaj0+QyB5IChpLGopKQogIGxldCBEOk1hdHJpeCAoRmluIEUpIChGaW4gKG0rMSnDl0ZpbiBkKSDihII6PWZ1biBlIHE9PkEgcS4xIHEuMiBlCiAgaGF2ZSBzcjpELnJhbms9ReKIp2ZpbnJhbmsg4oSCIEQubXVsVmVjTGluLmtlcj1kLXM6PQogICAgUmVjdGFuZ3VsYXJIMy5HYWxlLkZ1bGxPcmlnaW5hbFNlcGFyYXRlUm93c0RlYzI4LnUyX3RoZV90cnVlX2tlcm5lbF9vdmVyX2FuX2FjdHVhbF9iZWZvcmVfbWFya3NfZnVsbHNwYXJrX3NlbmRlcl9jaGFydF9oYXNfdGhlX3Vucm91bmRlZF9uYXRpdmVfdF9kaW1lbnNpb25fZGVjMjcgbWFzcyBzZC5sZSBkaCBvd24gdyBsaXZlCiAgaGF2ZSByYW5rU2VuZDpmaW5yYW5rIOKEgiDihpEoRmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gKG0rMSk9Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoc25kIGkpKSk9RTo9YnkKICAgIGhhdmUgaDo9c3IuMQogICAgcncgW01hdHJpeC5yYW5rX2VxX2ZpbnJhbmtfc3Bhbl9jb2xzXSBhdCBoCiAgICBjaGFuZ2UgZmlucmFuayDihIIgKHNwYW4g4oSCIChTZXQucmFuZ2UgKGZ1biBxOkZpbiAobSsxKcOXRmluIGQ9PkEgcS4xIHEuMikpKT1FIGF0IGgKICAgIHJ3IFtzZW5kRXFdCiAgICBleGFjdCBoCiAgaGF2ZSBmdWxsOkZpbnNldC51bml2LnN1cCAoZnVuIGk6RmluIChtKzEpPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHNuZCBpKSk94oqkOj1ieQogICAgYXBwbHkgU3VibW9kdWxlLmVxX29mX2xlX29mX2ZpbnJhbmtfbGUgbGVfdG9wCiAgICBydyBbZmlucmFua190b3AsTW9kdWxlLmZpbnJhbmtfcGksRmludHlwZS5jYXJkX2ZpbixyYW5rU2VuZF0KICBoYXZlIHBSYW5rIChoOkZpbiBwKTpmaW5yYW5rIOKEgiDihpEoRmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChwcnMgaCBpKSkpPW0qZDo9YnkKICAgIHJ3IFtzaG93IChGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHBycyBoIGkpKSk9CiAgICAgICAgc3BhbiDihIIgKFNldC5yYW5nZSAoQyBoLmNhc3RTdWNjKSkgZnJvbSByZWN2RXEgaC5jYXN0U3VjY10KICAgIGV4YWN0IG1kIGguY2FzdFN1Y2MKICBoYXZlIGVSYW5rOmZpbnJhbmsg4oSCIOKGkShGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGV4dHJhIGkpKSk9bSpkOj1ieQogICAgcncgW3Nob3cgKEZpbnNldC51bml2LnN1cCAoZnVuIGk6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoZXh0cmEgaSkpKT0KICAgICAgICBzcGFuIOKEgiAoU2V0LnJhbmdlIChDIChGaW4ubGFzdCBwKSkpIGZyb20gcmVjdkVxIChGaW4ubGFzdCBwKV0KICAgIGV4YWN0IG1kIChGaW4ubGFzdCBwKQogIGhhdmUgb3JpZ2luYWwgKE06RmluIChtKzEp4oaSRmluIEXihpLihIIpOk3iiIhVJ+KGlE3iiIhV4oin4oiAaDpGaW4gcCxNIGZpcnN04oiIc3BhbiDihIIgKFNldC5yYW5nZSAoQyBoLmNhc3RTdWNjKSk6PWVxVSBNCiAgaGF2ZSB0cnVlVSAoTTpGaW4gKG0rMSnihpJGaW4gReKGkuKEgik6TeKIiFUn4oaUCiAgICAgICjiiIBpLE0gaeKIiG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoc25kIGkpKeKIpyjiiJFpLE0gaSk9MOKIpwogICAgICDiiIBoOkZpbiBwLE0gMOKIiEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaikpOj1ieQogICAgcncgW29yaWdpbmFsIE1dCiAgICBjb25zdHJ1Y3RvcgogICAgwrcgcmludHJvIOKfqG11LHBy4p+pCiAgICAgIHJlZmluZSDin6g/Xyw/Xyw/X+KfqQogICAgICDCtyBpbnRybyBpCiAgICAgICAgaGF2ZSBoOj1TdWJtb2R1bGUubWVtX3BpLm1wIG11LjEgaSAoU2V0Lm1lbV91bml2IGkpCiAgICAgICAgY2hhbmdlIE0gaeKIiG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAobGFiICguaW5sIGkpKQogICAgICAgIHJ3IFtzYW1lXQogICAgICAgIGV4YWN0IGgKICAgICAgwrcgc2ltcGEgb25seSBbTGluZWFyTWFwLnN1bV9hcHBseSxMaW5lYXJNYXAucHJval9hcHBseV0gdXNpbmcgTGluZWFyTWFwLm1lbV9rZXIubXAgbXUuMgogICAgICDCtyBpbnRybyBoCiAgICAgICAgY2hhbmdlIE0gMOKIiEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAobGFiICguaW5yIChoLmNhc3RTdWNjLGopKSkpCiAgICAgICAgcncgW3JlY3ZFcSBoLmNhc3RTdWNjLOKGkGZpcnN0MF0KICAgICAgICBleGFjdCBwciBoCiAgICDCtyByaW50cm8g4p+oZWFjaCx6ZXJvLHBy4p+pCiAgICAgIHJlZmluZSDin6jin6g/Xyw/X+KfqSw/X+KfqQogICAgICDCtyBhcHBseSBTdWJtb2R1bGUubWVtX3BpLm1wcgogICAgICAgIGludHJvIGkgXwogICAgICAgIGhhdmUgaDo9ZWFjaCBpCiAgICAgICAgY2hhbmdlIE0gaeKIiG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAobGFiICguaW5sIGkpKSBhdCBoCiAgICAgICAgcncgW3NhbWVdIGF0IGgKICAgICAgICBleGFjdCBoCiAgICAgIMK3IGFwcGx5IExpbmVhck1hcC5tZW1fa2VyLm1wcgogICAgICAgIHNpbXBhIG9ubHkgW0xpbmVhck1hcC5zdW1fYXBwbHksTGluZWFyTWFwLnByb2pfYXBwbHldIHVzaW5nIHplcm8KICAgICAgwrcgaW50cm8gaAogICAgICAgIGhhdmUgeDo9cHIgaAogICAgICAgIGNoYW5nZSBNIDDiiIhGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGxhYiAoLmluciAoaC5jYXN0U3VjYyxqKSkpKSBhdCB4CiAgICAgICAgcncgW3JlY3ZFcSBoLmNhc3RTdWNjLOKGkGZpcnN0MF0gYXQgeAogICAgICAgIGV4YWN0IHgKICBoYXZlIHRydWVQYXkgKE06RmluIChtKzEp4oaSRmluIEXihpLihIIpIChtbTpN4oiIVScpKG56Ok3iiaAwKTpzcGFuIOKEgiAoU2V0LnJhbmdlIE0p4oqUCiAgICAgIEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoZXh0cmEgaikpPeKKpDo9YnkKICAgIHJ3IFtzaG93IEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoZXh0cmEgaikpPQogICAgICAgc3BhbiDihIIgKFNldC5yYW5nZSAoQyAoRmluLmxhc3QgcCkpKSBmcm9tIHJlY3ZFcSAoRmluLmxhc3QgcCldCiAgICBleGFjdCBwYXkgTSBtbSBuegogIGV4YWN0IG5hdGl2ZUZyZWVBY3R1YWxQb3NpdGl2ZVByaXZhdGVSYW5rR29vZEZyb21UaGVPcmlnaW5hbFNhbWVSYXdDaG9zZW5Pd25lckFuZFJlc3RyaWN0ZWRTZW5kZXJQYXltZW50RGVjMjgKICAgIGRpbSBvcmQgc25kIHBycyBleHRyYSB2IHJhdyAoZnVuIGk9Pm9udG8gKC5pbmwgaSkpIChmdW4gaCBqPT5vbnRvICguaW5yIChoLmNhc3RTdWNjLGopKSkKICAgIChmdW4gaj0+b250byAoLmluciAoRmluLmxhc3QgcCxqKSkpIGZ1bGwgcFJhbmsgZVJhbmsgVScgdHJ1ZVUgZGltVSB0cnVlUGF5CgplbmQKZW5kIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCg==', 'ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28.audit.lean': 'aW1wb3J0IEFjdHVhbEZ1bGxXaWR0aEZyZWVOYXRpdmVQb3NpdGl2ZVByaXZhdGVCZWZvcmVTcGVjdHJ1bVJhbmtXaXRuZXNzQXRFdmVyeU9yaWdpbmFsSm9pbnRSb3N0ZXJGcm9tVGhlVHJ1ZVBhcGVySW50ZWdlclBheW1lbnRzRGVjMjgKbmFtZXNwYWNlIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCm9wZW4gTWF0cml4IE12UG9seW5vbWlhbCBNb2R1bGUgTGluZWFyTWFwIFN1Ym1vZHVsZSBTZXQKb3BlbiBzY29wZWQgQmlnT3BlcmF0b3JzIENsYXNzaWNhbApzZXRfb3B0aW9uIGF1dG9JbXBsaWNpdCBmYWxzZQpub25jb21wdXRhYmxlIHNlY3Rpb24KZXhhbXBsZQogICAge0IgdSBmIEUgZCBtIHAgczrihJV9KGhlOkU9MiooQisxKStmKShkaW06Qj1kK3UpCiAgICAob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKGRwOjLiiaRkKSh1cDoy4omkdSkobWFzczpFPW0qZCtzKShwb3M6MDxzKShzZDpzPGQpKGZpbGw6c+KJpG0pCiAgICAoYWZmb3JkOnAqc+KJpGQtcykoZml0OmQtcy1wKnPiiaRtLXMrMSk6CiAgICDiiIN2OkZpbiAoQisxKeKGkuKEgixGdW5jdGlvbi5JbmplY3RpdmUgdiDiiKcgRnVuY3Rpb24uSW5qZWN0aXZlIChmdW4gaT0+diBpXjIpIOKIpwogICAgICDiiIBsYWI6KEZpbiAobSsxKeKKlShGaW4gKHArMSnDl0ZpbiBtKSnihqpGaW4gKEIrMSksCiAgICAgIOKIg3JhdzpVMkN1dFJhdzEzMTQgQiB1IGbihpLihIIsCiAgICAgICAgbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpCiAgICAgICAgIChmdW4gaT0+bGFiICguaW5sIGkpKSAoZnVuIGggaT0+bGFiICguaW5yIChoLmNhc3RTdWNjLGkpKSkgKGZ1biBpPT5sYWIgKC5pbnIgKEZpbi5sYXN0IHAsaSkpKSB2IChkLXMtcCpzKSByYXc6PWFjdHVhbF9mcmVlX25hdGl2ZV9wb3NpdGl2ZV9wcml2YXRlX3ByZWxhbmRfaGFzX3RoZV90cnVlX29yaWdpbmFsX2FsbF9hbmRfc3RhY2tlZF9yYW5rX3Rlc3RzX29uX29uZV9yYXdfZm9yX2VhY2hfam9pbnRfb3JpZ2luYWxfcm9zdGVyX2RlYzI4IGhlIGRpbSBvcmQgZHAgdXAgbWFzcyBwb3Mgc2QgZmlsbCBhZmZvcmQgZml0CiNwcmludCBheGlvbXMgYWN0dWFsX2ZyZWVfbmF0aXZlX3Bvc2l0aXZlX3ByaXZhdGVfcHJlbGFuZF9oYXNfdGhlX3RydWVfb3JpZ2luYWxfYWxsX2FuZF9zdGFja2VkX3JhbmtfdGVzdHNfb25fb25lX3Jhd19mb3JfZWFjaF9qb2ludF9vcmlnaW5hbF9yb3N0ZXJfZGVjMjgKZW5kCmVuZCBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsNjExMAo=', 'STAGE8-SOURCE-ONLY-EXACT-IMPORT-CHANGE.json': 'ewogICJzdGF0dXMiOiAic291cmNlLW9ubHk7IHdhaXQgZm9yIHNldmVuIGFjdHVhbCBmaXJzdC1mcmVlIHByb29mcyBhbmQgZnVsbCBzaGFyZWQgUDEgZG9ub3IgcmVzdG9yZSwgbmV2ZXIgY2xhaW0gYSBuZXcgdGhlb3JlbSB1bnRpbCBvcmRpbmFyeSBzdHJpY3QvZXhhY3QgdHlwZWQvMyBheGlvbXMvaW5kZXBlbmRlbnQgSyIsCiAgInN0YWdlOF9zdGVtIjogIkFjdHVhbEZ1bGxXaWR0aEZyZWVOYXRpdmVQb3NpdGl2ZVByaXZhdGVCZWZvcmVTcGVjdHJ1bVJhbmtXaXRuZXNzQXRFdmVyeU9yaWdpbmFsSm9pbnRSb3N0ZXJGcm9tVGhlVHJ1ZVBhcGVySW50ZWdlclBheW1lbnRzRGVjMjgiLAogICJvcmlnaW5hbF9zdGFnZThfc291cmNlX3NoYSI6ICIxOTkzYjRhNmVkY2U0NWUyNmM4ZTM2ZWRmZGVmMGM1YzdhMDVlMTQ1NGM2OGM4MWNkYTM4ZjhjNWNkNjdkNzk3IiwKICAic3RhZ2U4X2ltcG9ydF9vbmx5X3JldmlzaW9uX3NoYSI6ICI5Yzk5ZDI4YTdhOTJjMmMyNmZhZTRkZmU5YzNlYzE1Mjc5Y2M5N2NhNDYzYmUxZTlhODFiM2VhMDU2MDAxNGRjIiwKICAic3RhZ2U4X2F1ZGl0X29yaWdpbmFsX3NoYSI6ICJkNGQ4MjU4ZDAwZjJhYzcxYThkYzlhOWYzZmY0M2UyMTJhZTc2YmYwYWQ1ZTQ4NDM0MDk1MzJhNGQ4YzM4OWQxIiwKICAic2VsZWN0ZWRfYWN0dWFsX3RocmVlX3RoZW9yZW1fdHlwZV9hdWRpdF9zb3VyY2Vfc2hhIjogIjUwNjg2YzYwNGQ5OTQyYTdmMGY1MGE5NDhiNDlkZDE0ZGM2ZGQxNDk4ODNiM2UwYzhkMWU2MmVlODk2YThkMmIiLAogICJzZWxlY3RlZF9ib2R5X2ltcG9ydF9vbmx5X3JldmlzaW9uX3NoYSI6ICIzNmFiNjI1NmE0ZWVhNDA3ZWQyZTM5YmRmYWQxZDllYjY0NjQ4Nzc4ZDU1NWQ3ZmE4MDI4OTkzZjE1NjQxMDVkIiwKICAiYWN0dWFsX1AxUjZfdGVybWluYWxfcmF3X3NoYSI6ICIxODBlNGRlNTczZTFmYzg4OGY4N2NkOTY1YWViYTUyNDQwYTA0MDFmOGZhNjY3YWEyMjVjNmQ3ODg4OTc3OGI3IiwKICAiYWN0dWFsX1AxUjZfYXJjaGl2ZV9zaGEiOiAiNzAyZjYwNWUyYmVlZDNjOWE5YmJlODBkNGU1ZDk4YmViMDk5Y2RmZDNmYWY1ZGE0OThhN2M0MjdlMDhkN2QwMyIsCiAgImFjdHVhbF9QMVI2X2pvYiI6IDE2MTg4MDU1NTI4NywKICAiZmlyc3Q3X3NvdXJjZV9zaGEiOiAiMzUwNzY1ODYwMjlhNmQyN2FhNWI3MTZkYTRiNWRjZTI2YWU5MzBiMjJiMmI5MjZlYWI0MDg0MWYyYjQzOWZjZCIsCiAgIm5ld19zY29wZV9lZmZlY3QiOiAibm9uZTsgc3RhZ2U4IHRydWUgcGh5c2ljYWwgYmVmb3JlLXNwZWN0cnVtIHdpdG5lc3Mgb25seSIKfQo=', 'STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json': 'ewogICJvbGRfc291cmNlX3NoYTI1NiI6ICI5Yzk5ZDI4YTdhOTJjMmMyNmZhZTRkZmU5YzNlYzE1Mjc5Y2M5N2NhNDYzYmUxZTlhODFiM2VhMDU2MDAxNGRjIiwKICAibmV3X3NvdXJjZV9zaGEyNTYiOiAiZTJjYjY3NWEyZGQzOTM2N2VhNTBiY2U4OTU0YWI0MWJhNGQyYzhlZmVhYjU0YzE3YzQ4MzQ3MjE2ZTA1ZGFkZCIsCiAgInVuY2hhbmdlZF9hdWRpdF9zaGEyNTYiOiAiZDRkODI1OGQwMGYyYWM3MWE4ZGM5YTlmM2ZmNDNlMjEyYWU3NmJmMGFkNWU0ODQzNDA5NTMyYTRkOGMzODlkMSIsCiAgInNvdXJjZV9vbmx5X29ic2VydmVkX3YxMjJfZmFpbHVyZSI6ICJsaW5lNTEgdW5leHBlY3RlZCBDKCB0aGVuIHJlbWFpbmluZyBzeW50YXggY2FzY2FkZTsgdXNlIGV4YWN0IGFscmVhZHkgb2JzZXJ2ZWQgbGV4aWNhbCBzcGFjaW5nIGFuZCBleHBsaWNpdCBTdWJtb2R1bGUgY29lcmNpb25zIGZyb20gYWNjZXB0ZWQgc3RhZ2U3IG9ubHkiLAogICJ3aGl0ZXNwYWNlX25hbWVzIjogMTcsCiAgIndoaXRlc3BhY2VfZm9sbG93aW5nX2JpbmRlcnMiOiA2LAogICJleHBsaWNpdF9zdWJtb2R1bGVfcmFua19jb2VyY2lvbnMiOiAzLAogICJub19zdGF0ZW1lbnRfb3JfcHJvb2ZfbG9naWNfY2hhbmdlIjogdHJ1ZSwKICAicHJpb3JfYWNjZXB0ZWRfc2V2ZW5fcmVwbGF5IjogZmFsc2UsCiAgImFjdHVhbF9hY2NlcHRlZF9zZWxlY3Rvcl9yZXBsYXkiOiBmYWxzZQp9Cg=='}
for n,b64 in embedded.items():(p1/n).write_bytes(base64.b64decode(b64,validate=True))
meta=json.loads((p1/'STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json').read_text())
assert H((p1/('ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28'+'.lean')).read_bytes())==meta['new_source_sha256'] and H((p1/('ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28'+'.audit.lean')).read_bytes())==meta['unchanged_audit_sha256']
(R/'REUSED-ACTUAL-SELECTED-P1-STAGE8.json').write_text(json.dumps({'actual_v122_selector_original_pin':pin,'actual_type_std3_receipt':rec,'prior_selector_generation_or_independent_K_again':False,'only_new_proof':'Stage8'},indent=2)+'\n')
print('REUSED_ACTUAL_V122_SELECTOR_RAW_NO_PREVIOUS_PROOF_REPLAY',pin['selected_raw_sha256'],flush=True)

P1_RESTORE_ACTUAL_ONLY

# Both new stages depend only on accepted exact physical parents; Stage9's
# new selected definition directly imports v122 selected51, not Stage8.
# A separate subshell preserves errexit semantics of the unchanged R10 body.
set +e
(
set -euo pipefail
Sel=SelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29
Stage8=ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28
P1="$CAP/p1-actual-donors"
# Only now is the actual source stage8 attempted.
# Original bodies unchanged;
# its only import change is to the just accepted exact selected common P1 roots.
cp "$P1/$Stage8.lean" "$P1/$Stage8.audit.lean" "$P1/STAGE8-SOURCE-ONLY-EXACT-IMPORT-CHANGE.json" "$P1/STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json" .
python3 - "$Stage8" <<'NAMES_STAGE8'
from pathlib import Path
import re,sys,json
m=sys.argv[1];s=Path(m+'.audit.lean').read_text();n=re.findall(r'^#print axioms (\w+)',s,re.M);assert len(n)==1 and len(re.findall(r'^example\b',s,re.M))==1
Path(m+'.types-axioms-names.json').write_text(json.dumps(n)+'\n')
NAMES_STAGE8
if ! /usr/bin/time -v timeout 330 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$Stage8.olean" "$Stage8.lean" > "$Stage8-STRICT.log" 2>&1;then tail -140 "$Stage8-STRICT.log";exit 88;fi
if ! /usr/bin/time -v timeout 360 "$fixed_bin/leanchecker" -v "$Stage8" > "$Stage8-INDEPENDENT-K.log" 2>&1;then tail -140 "$Stage8-INDEPENDENT-K.log";return_positive "$Stage8" 8 K;exit 89;fi
grep -F "replaying $Stage8" "$Stage8-INDEPENDENT-K.log"
if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "$Stage8.audit.lean" > "$Stage8-TYPE-AXIOMS.log" 2>&1;then tail -140 "$Stage8-TYPE-AXIOMS.log";return_positive "$Stage8" 8 TYPE-AXIOMS;exit 90;fi
if ! python3 - "$Stage8" <<'STAGE8_AUDIT'
from pathlib import Path
import re,sys,json
m=sys.argv[1];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
[n]=json.loads(Path(m+'.types-axioms-names.json').read_text());want='RectangularH3.Gale.Actual6110.'+n
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S);assert len(rows)==1 and rows[0][0]==want
v=[x.strip() for x in rows[0][1].split(',') if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'}
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':1,'axioms':{want:v},'official_effect':'none; actual local physical positive-private bank only'},indent=2)+'\n')
STAGE8_AUDIT
then return_positive "$Stage8" 8 TYPE-AXIOMS-RECEIPT;exit 91;fi
return_positive "$Stage8" 8 ACCEPTED

)
stage8_status=$?
set -e
if [[ "$stage8_status" == 0 ]];then
 echo "STAGE8_ACCEPTED_EARLY_RECEIPT_NOW_INDEPENDENT_STAGE9"
elif [[ "$stage8_status" == 88 ]];then
 # Only an actual ordinary Lean strict error with exit1 can allow the
 # independent Stage9. No unaccepted .olean may remain in LEAN_PATH.
 STAGE8_NAME=ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28
 [[ -f "$STAGE8_NAME-STRICT.log" && ! -e "$STAGE8_NAME.olean" ]]
 grep -E "^$STAGE8_NAME\.lean:[0-9]+:[0-9]+: error:" "$STAGE8_NAME-STRICT.log" >/dev/null
 grep -E 'Exit status: 1$' "$STAGE8_NAME-STRICT.log" >/dev/null
 if grep -Ei 'out of memory|memory limit|killed|segmentation fault|signal [0-9]+|timeout|unknown module prefix|object file.*does not exist|unknown package|no such file or directory|command not found|permission denied' "$STAGE8_NAME-STRICT.log" | grep -v '^\s*Command being timed:' >/dev/null;then
  echo "STAGE8_UNSAFE_RUNTIME_OR_MISSING_PROVIDER_STOP";exit "$stage8_status"
 fi
 echo "STAGE8_UNACCEPTED_ORDINARY_STRICT_ERROR_ONLY_INDEPENDENT_STAGE9_PRIOR_ACCEPTED_RAW_ONLY"
else
 echo "STAGE8_NONSTRICT_OR_TRANSPORT_FAILURE_STOP $stage8_status";exit "$stage8_status"
fi
# Stage9 directly imports only old selected51 on fixed exact base and the
# newly checked original v125 definition. No unaccepted Stage8 output needed.
python3 - "$W" <<'EXACT_V125_ONLY_DONOR'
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
ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'

pin={'commit': '8ad8de109aa22ce812126e5bea9df8f255496102', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161946673050-H3-U2-P2R6-Actual-Five-Original-Private-Units-And-First-Shared-P3-Coordinates-Dec29.tar.xz.b64.txt', 'base64': True, 'archive_sha256': '6812e34654a8c44fc04c3458ac7e1f368aa19a20f24a27f9430f5dec65c8637d', 'archive_bytes': 588476, 'raw_sha256': '34101078e8cb35583c39fcae21fdea8fabc3d3250d5ada0a93665818d8a24bbb', 'raw_bytes': 503720, 'inner_sha256_rows': 37, 'source_sha256': '0532d1e40aae172555bff2db03363843967c8542b57b07a52ae1e8e9d7a7fe3a'}
if 'parts' in pin:
 chunks=[]
 for q in pin['parts']:
  b=get(pin['commit'],q['path'])
  assert len(b)==q['text_bytes'] and H(b)==q['text_sha256']
  z=base64.b64decode(b''.join(b.split()),validate=True)
  assert len(z)==q['decoded_bytes'] and H(z)==q['decoded_sha256']
  chunks.append(z)
 b=b''.join(chunks)
else:
 b=get(pin['commit'],pin['path'])
 if pin['base64']:b=base64.b64decode(b''.join(b.split()),validate=True)
assert len(b)==pin['archive_bytes'] and H(b)==pin['archive_sha256']
fs=unpack(b);assert len(fs)-1==37
m='AChangeOfCoordinatesOnTheOneOriginalNodalAmbientCarriesTheWholeUncutGaleSenderEveryDedicatedFirstOwnerConditionAndAllAdditionalComponentsSimultaneouslyWithoutLosingZeroDirectionsDec28'
raw=fs['accepted/'+m+'.olean']
assert len(raw)==pin['raw_bytes'] and H(raw)==pin['raw_sha256']
source=fs['sources/'+m+'.lean']
assert H(source)==pin['source_sha256']
assert hashlib.sha256(source.decode().split('def nativePostprivateRosterPaymentsDec28',1)[1].split('theorem ',1)[0].encode()).hexdigest()=='6b97f7fa24354e489732ddbd9f17a7210f7b79b9cad442c2f8a5086a53226c20'
audit=fs['logs/'+m+'.audit.log'].decode()
ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.S)
assert len(ax)==1 and ax[0][0]=='RectangularH3.Gale.ActualAllUnroundedDedicatedAndSharedBillsDec28.one_linear_ambient_equivalence_with_all_original_private_and_additional_owner_images_preserves_both_uncut_and_survivor_budgets_and_every_required_last_direction_dec28'
assert set(x.strip() for x in ax[0][1].split(','))=={'propext','Classical.choice','Quot.sound'}
assert 'replaying '+m in fs['logs/'+m+'.independent-K.log'].decode()
R=w/'results';q=cap/'positive-stage9-exact-v125';q.mkdir(exist_ok=False);d=q/'donor';d.mkdir()
(d/(m+'.olean')).write_bytes(raw)
for n,b64 in {'stage9-source-only-receipt.json': 'ewogICJzdGF0dXMiOiAiU09VUkNFLU9OTFksIHdhaXRzIGZvciBhY3R1YWwgU3RhZ2U4IGFjY2VwdGFuY2UgYW5kIGV4YWN0IHYxMjUgZG9ub3IgZHVhbCByZWNlaXB0LiBObyBuZXcgTGVhbi9LIHJ1bi4iLAogICJvbmx5X3NlbGVjdGVkX29yaWdpbmFsX25vbl90aGVvcmVtX3Jvb3QiOiAiUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbEFsbFVucm91bmRlZERlZGljYXRlZEFuZFNoYXJlZEJpbGxzRGVjMjgubmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IiwKICAib3JpZ2luYWxfZG9ub3Jfc291cmNlX3NoYTI1NiI6ICIwNTMyZDFlNDBhYWUxNzI1NTViZmYyZGIwMzM2Mzg0Mzk2N2M4NTQyYjU3YjA3YTUyYWUxZThlOWQ3YTdmZTNhIiwKICAib2xkX1AxX3NlbGVjdG9yX3Jhd19hbHJlYWR5X2FjY2VwdGVkIjogIjRjMDM5NTQ1NGMyNDkxM2YyMGM1MGVjOTFjMDlkNzJhZGY1YWM3ZjdmMWRjNTU1MWUwYzVhNTJkM2Q3MmM4MWYiLAogICJvbGRfUjIxX2FjdHVhbF9kaW1lbnNpb25fZGVjbGFyYXRpb25fYWxyZWFkeV9zZWxlY3RlZCI6ICJSZWN0YW5ndWxhckgzLkdhbGUuQWxsVHJ1ZVJhd1Vucm91bmRlZEJlZm9yZVNwZWN0cnVtRGVjMjguYWxsX29yaWdpbmFsX3NlbmRlcl9wbGFuZXNfb2ZfZGltZW5zaW9uX2RfcmVhbGx5X3NwYW5uaW5nX3RoZV91bnJvdW5kZWRfYW1iaWVudF9wYXlfdGhlX2xpdGVyYWxfemVyb19zdW1fbm9kYWxfc2VuZGVyX2RpbWVuc2lvbl9kZWMyOCIsCiAgIm9sZF9zdGFnZTlfc291cmNlX3NoYTI1NiI6ICJiMDk0MGNiNTA3ZDEyNDViYWJhNWQ2MGViNmI1YzYxNmY1NmY0NmI0MzYxYWZhZTEzYjU3ZWFhNGZlYTcyNmRhIiwKICAibmV3X3N0YWdlOV9zb3VyY2Vfc2hhMjU2IjogIjAwN2E5MTU2ZWJkMGYwODNmMDJhZmM4NDg4YWJhYzk5NTIwNGQ1MzAxYmI5MDA3MmQ2YjYwMGQ2NmY4ZjlhMWYiLAogICJ1bmNoYW5nZWRfYXVkaXRfc2hhMjU2IjogIjQ0ZTIxMjQxNGQ0MTZhMmU5ZDM2N2UwZGVkY2U1NzdkZGEzNjZiMjdhMjVhMmZmMzc0OWJlYmU0MDJiYjZiMzYiLAogICJjaGFuZ2VkX2ltcG9ydHMiOiBbCiAgICAiQXRBbkFjdHVhbEZ1bGxGcmVlUHJpdmF0ZVJhd1dpdGhBbGxSYW5rVGVzdHNFdmVyeVRydWVDdXRSZWNlaXZlckFuZFN1cnZpdmluZ1BoeXNpY2FsU2VuZGVySXNSZWNvdmVyZWRXaXRoTm9FeHRyYUdlb21ldHJ5RGVjMjgiLAogICAgIkJvdGhTbWFsbEFuZEZ1bGxGcmVlQ2hhcnRTdXBwbGllcnNQYXlUaGVTYW1lVHJ1ZU9yaWdpbmFsU2VuZGluZ0tlcm5lbERpbWVuc2lvbkZyb21UaGVpckFjdHVhbFNwYW5uaW5nT3JpZ2luYWxPd25lcnNBbmROb3RoaW5nRWxzZURlYzI4IiwKICAgICJBQ2hhbmdlT2ZDb29yZGluYXRlc09uVGhlT25lT3JpZ2luYWxOb2RhbEFtYmllbnRDYXJyaWVzVGhlV2hvbGVVbmN1dEdhbGVTZW5kZXJFdmVyeURlZGljYXRlZEZpcnN0T3duZXJDb25kaXRpb25BbmRBbGxBZGRpdGlvbmFsQ29tcG9uZW50c1NpbXVsdGFuZW91c2x5V2l0aG91dExvc2luZ1plcm9EaXJlY3Rpb25zRGVjMjgiCiAgXSwKICAibmV3X2ltcG9ydHMiOiBbCiAgICAiQXRBbkFjdHVhbEZ1bGxGcmVlUHJpdmF0ZVJhd1dpdGhBbGxSYW5rVGVzdHNFdmVyeVRydWVDdXRSZWNlaXZlckFuZFN1cnZpdmluZ1BoeXNpY2FsU2VuZGVySXNSZWNvdmVyZWRXaXRoTm9FeHRyYUdlb21ldHJ5RGVjMjgiLAogICAgIlNlbGVjdGVkT3JpZ2luYWxOYXRpdmVQb3N0cHJpdmF0ZVJvc3RlclBheW1lbnREZWZpbml0aW9uT25FeGFjdEZyZWVQaHlzaWNhbFN0YWdlc0RlYzI5IgogIF0sCiAgInNhbWVfb2JzZXJ2ZWRfbGV4aWNhbF9zcGFjaW5nX2NvdW50IjogNiwKICAic2FtZV9vYnNlcnZlZF9leHBsaWNpdF9zdXBfcmFua19jb2VyY2lvbl9jb3VudCI6IDEsCiAgIm5vX25ld19hc3N1bXB0aW9ucyI6IHRydWUKfQo=', 'EXACT-ONE-ORIGINAL-NATIVE-POSTPRIVATE-ROOT.txt': 'UmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbEFsbFVucm91bmRlZERlZGljYXRlZEFuZFNoYXJlZEJpbGxzRGVjMjgubmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4Cg==', 'AuditSelectedOriginalNativePostprivateRosterPaymentDefinitionOnExactFreePhysicalStagesDec29.lean': 'aW1wb3J0IFNlbGVjdGVkT3JpZ2luYWxOYXRpdmVQb3N0cHJpdmF0ZVJvc3RlclBheW1lbnREZWZpbml0aW9uT25FeGFjdEZyZWVQaHlzaWNhbFN0YWdlc0RlYzI5Cm5hbWVzcGFjZSBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsQWxsVW5yb3VuZGVkRGVkaWNhdGVkQW5kU2hhcmVkQmlsbHNEZWMyOApvcGVuIE1vZHVsZSBNYXRyaXggTGluZWFyTWFwIFN1Ym1vZHVsZQpvcGVuIHNjb3BlZCBCaWdPcGVyYXRvcnMKbm9uY29tcHV0YWJsZSBzZWN0aW9uCmV4YW1wbGUgIHtJIEogUCBBOlR5cGV9W0ZpbnR5cGUgSV1bRmludHlwZSBKXVtBZGRDb21tR3JvdXAgQV1bTW9kdWxlIOKEgiBBXQogKHQgayBzOuKElSkoZmlyc3Q6SSkoVTpJ4oaSU3VibW9kdWxlIOKEgiBBKShSOlVuaXTiipVQ4oaSSuKGklN1Ym1vZHVsZSDihIIgQSkgOgogbmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IHQgayBzIGZpcnN0IFUgUiA9ICgKIGxldCBEOj1mdW4geTpVbml04oqVUD0+4qiGaixSIHkgagogbGV0IEI6U3VibW9kdWxlIOKEgiAoSeKGkkEpOj1TdWJtb2R1bGUucGkgU2V0LnVuaXYgVeKKkyjiiJFpOkksKExpbmVhck1hcC5wcm9qIGk6KEnihpJBKeKGkuKCl1vihIJdQSkpLmtlcgogbGV0IFo6PULiipPiqIV5OlAsKEQgKC5pbnIgeSkpLmNvbWFwIChMaW5lYXJNYXAucHJvaiBmaXJzdCkKIGZpbnJhbmsg4oSCIELiiaR0IOKIpyBmaW5yYW5rIOKEgiBa4omkayDiiKcgc+KJpGZpbnJhbmsg4oSCIChB4qe4RCAoLmlubCAoKSkpIOKIpwogKOKIgHks4oiAdjpK4oaSQSwo4oiAaix2IGriiIhSIHkgainihpIo4oiRaix2IGopPTDihpLiiIBqLHYgaj0wKSDiiKcKICjiiIBNOlosTeKJoDDihpJzcGFuIOKEgiAoU2V0LnJhbmdlIE0udmFsKeKKlEQgKC5pbmwgKCkpPeKKpCkKICkgOj0gcmZsCiNwcmludCBheGlvbXMgbmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4CmVuZAplbmQgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbEFsbFVucm91bmRlZERlZGljYXRlZEFuZFNoYXJlZEJpbGxzRGVjMjgK', 'SelectSelectedOriginalNativePostprivateRosterPaymentDefinitionOnExactFreePhysicalStagesDec29.lean': 'bW9kdWxlCmltcG9ydCBMZWFuLlJlcGxheQppbXBvcnQgTGVhbi5VdGlsLkZvbGRDb25zdHMKb3BlbiBMZWFuCm5hbWVzcGFjZSBIM1N1YnNldApkZWYgc3RvcCB7zrE6VHlwZX0gKHM6U3RyaW5nKSA6IElPIM6xIDo9IHRocm93IDx8IElPLnVzZXJFcnJvciBzCmRlZiBzYW1lIChhIGI6Q29uc3RhbnRJbmZvKTpCb29sIDo9IElkLnJ1biBkbwogIGlmIGEubmFtZSAhPSBiLm5hbWUgfHwgYS50eXBlICE9IGIudHlwZSB8fCBhLmxldmVsUGFyYW1zICE9IGIubGV2ZWxQYXJhbXMgdGhlbiByZXR1cm4gZmFsc2UKICBtYXRjaCBhLGIgd2l0aAogIHwgLmRlZm5JbmZvIHgsLmRlZm5JbmZvIHkgPT4gcmV0dXJuIHggPT0geQogIHwgLnRobUluZm8geCwudGhtSW5mbyB5ID0+IHJldHVybiB4LmFsbCA9PSB5LmFsbAogIHwgLm9wYXF1ZUluZm8geCwub3BhcXVlSW5mbyB5ID0+IHJldHVybiB4ID09IHkKICB8IC5pbmR1Y3RJbmZvIHgsLmluZHVjdEluZm8geSA9PiByZXR1cm4geC5udW1QYXJhbXM9PXkubnVtUGFyYW1zICYmIHgubnVtSW5kaWNlcz09eS5udW1JbmRpY2VzICYmIHguYWxsPT15LmFsbCAmJiB4LmN0b3JzPT15LmN0b3JzICYmIHgubnVtTmVzdGVkPT15Lm51bU5lc3RlZCAmJiB4LmlzUmVjPT15LmlzUmVjICYmIHguaXNVbnNhZmU9PXkuaXNVbnNhZmUgJiYgeC5pc1JlZmxleGl2ZT09eS5pc1JlZmxleGl2ZQogIHwgLmN0b3JJbmZvIHgsLmN0b3JJbmZvIHkgPT4gcmV0dXJuIHg9PXkKICB8IC5yZWNJbmZvIHgsLnJlY0luZm8geSA9PiByZXR1cm4geD09eQogIHwgLmF4aW9tSW5mbyB4LC5heGlvbUluZm8geSA9PiByZXR1cm4geCA9PSB5CiAgfCBfLF8gPT4gcmV0dXJuIGZhbHNlCmRlZiBsaW5lcyAoczpTdHJpbmcpOkxpc3QgU3RyaW5nIDo9IChzLnNwbGl0T24gIlxuIikuZmlsdGVyICghwrcuaXNFbXB0eSkKZW5kIEgzU3Vic2V0Cm9wZW4gSDNTdWJzZXQKdW5zYWZlIGRlZiBzZWxlY3RBY3R1YWxPcmlnaW5hbEhpZ2hJbnRvT25lRXhpc3RpbmdOYXRpdmVBbmNob3IgKGFyZ3M6TGlzdCBTdHJpbmcpOklPIChFbnZpcm9ubWVudCDDlyBBcnJheSBJbXBvcnQpIDo9IGRvCiAgbGV0IFtwYXJlbnRzLHByb3ZpZGVycyxyb290cyxiYXNlTmFtZXMsb2JqRGlyLG91dCxmaWxlXSA6PWFyZ3MgfCBzdG9wICJwYXJlbnRzIHByb3ZpZGVycyByZXF1ZXN0ZWQgYmFzZU9yaWdpbmFsTmFtZXMgdGFyZ2V0TW9kdWxlIHBhdGgiCiAgaW5pdFNlYXJjaFBhdGggKOKGkGZpbmRTeXNyb290KQogIGxldCBzb21lIHJwIOKGkCBJTy5nZXRFbnYgIkgzX1ZFUklGSUVEX1JFQUxfUFJPVklERVJTIiB8IHN0b3AgIm1pc3NpbmcgcmVhbCBwcm92aWRlciBsaXN0IgogIExlYW4uc2VhcmNoUGF0aFJlZi5zZXQgKChycC5zcGxpdE9uICI6IikubWFwIFN5c3RlbS5GaWxlUGF0aC5taykKICBsZXQgaW1wb3J0czpBcnJheSBJbXBvcnQ6PSgobGluZXMgKOKGkElPLkZTLnJlYWRGaWxlIHBhcmVudHMpKS5tYXAgKGZ1biBuPT4oe21vZHVsZTo9bi50b05hbWV9OkltcG9ydCkpKS50b0FycmF5CiAgSU8ucHJpbnRsbiBzISJJTVBPUlRJTkdfTUVUQURBVEFfU0VMRUNURURfQU5DSE9SIHtpbXBvcnRzLnNpemV9IgogICjihpBJTy5nZXRTdGRvdXQpLmZsdXNoCiAgbGV0IG9yaWfihpBpbXBvcnRNb2R1bGVzIGltcG9ydHMge30gMCAobG9hZEV4dHM6PWZhbHNlKQogIGxldCBtdXQgYmFzZU9yaWdpbmFsOk5hbWVTZXQ6PXt9CiAgZm9yIG4gaW4gbGluZXMgKOKGkElPLkZTLnJlYWRGaWxlIGJhc2VOYW1lcykgZG8KICAgIGJhc2VPcmlnaW5hbDo9YmFzZU9yaWdpbmFsLmluc2VydCBuLnRvTmFtZQogIGxldCBtdXQgaW5kZXg6U3RkLkhhc2hNYXAgU3RyaW5nIChBcnJheSBTdHJpbmcpOj17fQogIGZvciByIGluIGxpbmVzICjihpBJTy5GUy5yZWFkRmlsZSBwcm92aWRlcnMpIGRvCiAgICBsZXQgW24sbV06PXIuc3BsaXRPbiAiXHQiIHwgc3RvcCAiYmFkIHByb3ZpZGVyIGRlY2xhcmF0aW9uL21vZHVsZSByb3ciCiAgICBsZXQgcHJpb3I6PShpbmRleFtuXT8pLmdldEQgI1tdCiAgICBpbmRleDo9aW5kZXguaW5zZXJ0IG4gKHByaW9yLnB1c2ggbSkKICBsZXQgbXV0IGRvbm9yOlN0ZC5IYXNoTWFwIE5hbWUgKEFycmF5IChTdHJpbmfDl0NvbnN0YW50SW5mbykpOj17fQogIGxldCBtdXQgbG9hZGVkOlN0ZC5IYXNoTWFwIFN0cmluZyBCb29sOj17fQogIGxldCBtdXQga2VlcDpBcnJheSBDb21wYWN0ZWRSZWdpb246PSNbXQogIGxldCBtdXQgdG9kbzpMaXN0IE5hbWU6PShsaW5lcyAo4oaQSU8uRlMucmVhZEZpbGUgcm9vdHMpKS5tYXAgU3RyaW5nLnRvTmFtZQogIGxldCBtdXQgc2VlbjpOYW1lU2V0Oj17fQogIGxldCBtdXQgYWRkOlN0ZC5IYXNoTWFwIE5hbWUgQ29uc3RhbnRJbmZvOj17fQogIGxldCBtdXQgbWlzc2luZzpBcnJheSBTdHJpbmc6PSNbXQogIGxldCBtdXQgbWlzc2luZ1NhbWU6QXJyYXkgU3RyaW5nOj0jW10KICBsZXQgbXV0IGNvbXBhcmlzb25zOkFycmF5IFN0cmluZzo9I1tdCiAgbGV0IG11dCBwbGFuOkFycmF5IFN0cmluZzo9I1tdCiAgbGV0IG11dCBwaHlzaWNhbGx5UmVhZDpBcnJheSBTdHJpbmc6PSNbXQogIGxldCBtdXQgcHJvb2ZWYXJpYW50IDogQXJyYXkgU3RyaW5nIDo9ICNbXQogIElPLnByaW50bG4gcyEiQU5DSE9SX0xPQURFRDsgUE9URU5USUFMX0RPTk9SX05BTUVTIHtpbmRleC5zaXplfSIKICAo4oaQSU8uZ2V0U3Rkb3V0KS5mbHVzaAogIHdoaWxlICF0b2RvLmlzRW1wdHkgZG8KICAgIGxldCBuOj10b2RvLmhlYWQhO3RvZG86PXRvZG8udGFpbCEKICAgIGlmIHNlZW4uY29udGFpbnMgbiB0aGVuIGNvbnRpbnVlCiAgICBzZWVuOj1zZWVuLmluc2VydCBuCiAgICBsZXQgcG9zc2libGU6PShpbmRleFtuLnRvU3RyaW5nIChlc2NhcGU6PWZhbHNlKV0/KS5nZXREICNbXQogICAgZm9yIG0gaW4gcG9zc2libGUgZG8KICAgICAgdW5sZXNzIGxvYWRlZC5jb250YWlucyBtIGRvCiAgICAgICAgbGV0IHBhdGggOj0gU3lzdGVtLkZpbGVQYXRoLm1rIChvYmpEaXIrKyIvIisrbSsrIi5vbGVhbiIpCiAgICAgICAgbGV0IChtZCxyZWcp4oaQcmVhZE1vZHVsZURhdGEgcGF0aAogICAgICAgIGxvYWRlZDo9bG9hZGVkLmluc2VydCBtIHRydWUKICAgICAgICBwaHlzaWNhbGx5UmVhZDo9cGh5c2ljYWxseVJlYWQucHVzaCBtCiAgICAgICAga2VlcDo9a2VlcC5wdXNoIHJlZwogICAgICAgIGZvciBjaSBpbiBtZC5jb25zdGFudHMgZG8KICAgICAgICAgIGxldCBwcmlvcjo9KGRvbm9yW2NpLm5hbWVdPykuZ2V0RCAjW10KICAgICAgICAgIGRvbm9yOj1kb25vci5pbnNlcnQgY2kubmFtZSAocHJpb3IucHVzaCAobSxjaSkpCiAgICBsZXQgY2hvaWNlczo9KGRvbm9yW25dPykuZ2V0RCAjW10KICAgIGlmIGxldCBzb21lIGV4aXN0aW5nOj1vcmlnLmZpbmQ/IG4gdGhlbgogICAgICBmb3IgKG0sYykgaW4gY2hvaWNlcyBkbwogICAgICAgIHVubGVzcyBzYW1lIGV4aXN0aW5nIGMgZG8gc3RvcCBzISJleGlzdGluZyBzZWxlY3RlZCBvcmlnaW5hbCBleGFjdCB0eXBlL2JvZHkgbWlzbWF0Y2gge219IHtufSIKICAgICAgICBjb21wYXJpc29uczo9Y29tcGFyaXNvbnMucHVzaCAobSsrIlx0Iisrbi50b1N0cmluZykKICAgICAgICBpZiBleGlzdGluZy52YWx1ZT8gKGFsbG93T3BhcXVlOj10cnVlKSAhPSBjLnZhbHVlPyAoYWxsb3dPcGFxdWU6PXRydWUpIHRoZW4KICAgICAgICAgIG1hdGNoIGV4aXN0aW5nLGMgd2l0aAogICAgICAgICAgfCAudGhtSW5mbyBfLC50aG1JbmZvIF8gPT4gcHJvb2ZWYXJpYW50Oj1wcm9vZlZhcmlhbnQucHVzaCAobSsrIlx0Iisrbi50b1N0cmluZykKICAgICAgICAgIHwgXyxfID0+IHN0b3AgcyEiZXhpc3Rpbmcgbm9uLXRoZW9yZW0gYm9keSBtaXNtYXRjaCB7bX0ge259IgogICAgICBpZiBjaG9pY2VzLmlzRW1wdHkgdGhlbgogICAgICAgIC0tIFJlZnVzZSBldmVuIGEgbm9uLWxpc3QgY29sbGlzaW9uIHdoZW4gaXRzIG93bmVyIGlzIG5vdCBhIHZlcmlmaWVkCiAgICAgICAgLS0gc3RhbmRhcmQgbW9kdWxlOyBubyBzb3VyY2UgaGlnaCBkZWNsYXJhdGlvbiBpcyBhbGxvd2VkIHRvIGJlCiAgICAgICAgLS0gcmVwbGFjZWQgYnkgYSBtZXJlbHkgc2FtZS1zcGVsbGVkIGNvcHkgaW4gdGhlIHBoeXNpY2FsIGVudmlyb25tZW50LgogICAgICAgIGxldCBzb21lIGlkeDo9b3JpZy5nZXRNb2R1bGVJZHhGb3I/IG4gfCBzdG9wIHMhIk1JU1NJTkdfT1JJR0lOQUxfT1dORVIge259IgogICAgICAgIGxldCBtOj1vcmlnLmhlYWRlci5tb2R1bGVOYW1lc1tpZHhdIQogICAgICAgIGlmICFiYXNlT3JpZ2luYWwuY29udGFpbnMgbSB0aGVuCiAgICAgICAgICBtaXNzaW5nU2FtZTo9bWlzc2luZ1NhbWUucHVzaCAobi50b1N0cmluZysrIiAoYWN0dWFsIGJhc2UgbW9kdWxlICIrK20udG9TdHJpbmcrKyIpIikKICAgICAgY29udGludWUKICAgIGlmIGNob2ljZXMuaXNFbXB0eSB0aGVuCiAgICAgIG1pc3Npbmc6PW1pc3NpbmcucHVzaCBuLnRvU3RyaW5nCiAgICAgIGNvbnRpbnVlCiAgICBsZXQgKG0sY2kpOj1jaG9pY2VzWzBdIQogICAgZm9yIChvdGhlcixjKSBpbiBjaG9pY2VzIGRvCiAgICAgIHVubGVzcyBzYW1lIGNpIGMgJiYgY2kudmFsdWU/IChhbGxvd09wYXF1ZTo9dHJ1ZSk9PWMudmFsdWU/IChhbGxvd09wYXF1ZTo9dHJ1ZSkgZG8KICAgICAgICBzdG9wIHMhInNlbGVjdGVkIGR1cGxpY2F0ZSBleGFjdCBkZWNsYXJhdGlvbiBtaXNtYXRjaCB7bX0ge290aGVyfSB7bn0iCiAgICBpZiBjaS5pc1Vuc2FmZSB8fCBjaS5pc1BhcnRpYWwgdGhlbiBzdG9wIHMhInVuc2FmZS9wYXJ0aWFsIG5ldyBkZWNsYXJhdGlvbiB7bn0iCiAgICBtYXRjaCBjaSB3aXRoCiAgICB8IC5heGlvbUluZm8gXyB8IC5xdW90SW5mbyBfID0+IHN0b3AgcyEiY2Fubm90IGludHJvZHVjZSBheGlvbS9xdW90aWVudCB7bn0iCiAgICB8IC5pbmR1Y3RJbmZvIGkgPT4gdG9kbzo9aS5hbGwrK2kuY3RvcnMrK3RvZG8KICAgIHwgLmN0b3JJbmZvIGMgPT4gdG9kbzo9Yy5pbmR1Y3Q6OnRvZG8KICAgIHwgLnJlY0luZm8gciA9PiB0b2RvOj1yLmFsbCsrdG9kbwogICAgfCBfID0+IHB1cmUgKCkKICAgIGFkZDo9YWRkLmluc2VydCBuIGNpCiAgICB1bmxlc3MgYWRkLnNpemUg4omkIDIwIGRvIHN0b3AgInJldmlld2VkIG1heGltdW0gbWlzc2luZyBkZWNsYXJhdGlvbiBjb3VudCBleGNlZWRlZCIKICAgIHBsYW46PXBsYW4ucHVzaCAobSsrIlx0Iisrbi50b1N0cmluZykKICAgIHRvZG86PWNpLmdldFVzZWRDb25zdGFudHNBc1NldC50b0xpc3QrK3RvZG8KICBJTy5GUy53cml0ZUZpbGUgKGZpbGUrKyIuc2VsZWN0ZWQudHN2IikgKFN0cmluZy5pbnRlcmNhbGF0ZSAiXG4iIHBsYW4udG9MaXN0KysiXG4iKQogIElPLkZTLndyaXRlRmlsZSAoZmlsZSsrIi5jb21wYXJlZC50c3YiKSAoU3RyaW5nLmludGVyY2FsYXRlICJcbiIgY29tcGFyaXNvbnMudG9MaXN0KysiXG4iKQogIElPLkZTLndyaXRlRmlsZSAoZmlsZSsrIi5waHlzaWNhbGx5LXJlYWQudHh0IikgKFN0cmluZy5pbnRlcmNhbGF0ZSAiXG4iIHBoeXNpY2FsbHlSZWFkLnRvTGlzdCsrIlxuIikKICBJTy5wcmludGxuIHMhIkxBWllfQUNUVUFMX1BBUkVOVFNfUkVBRCB7cGh5c2ljYWxseVJlYWQuc2l6ZX0gRVhBQ1RfT1JJR0lOQUxfVEVSTVMge2FkZC5zaXplfSIKICAo4oaQSU8uZ2V0U3Rkb3V0KS5mbHVzaAogIGZvciBuIGluIG1pc3NpbmcgZG8gSU8ucHJpbnRsbiAoIk1JU1NJTkdfRVhBQ1RfREVDTEFSQVRJT04gIisrbikKICBmb3IgbiBpbiBtaXNzaW5nU2FtZSBkbyBJTy5wcmludGxuICgiTUlTU0lOR19FWEFDVF9CQVNFX0RPTk9SX0NPTVBBUkUgIisrbikKICB1bmxlc3MgbWlzc2luZy5pc0VtcHR5ICYmIG1pc3NpbmdTYW1lLmlzRW1wdHkgZG8gc3RvcCAib3JpZ2luYWwgc2VsZWN0ZWQgaW5wdXRzIGluY29tcGxldGU7IG5vIHJlcGxheSBwZXJmb3JtZWQiCiAgSU8uRlMud3JpdGVGaWxlIChmaWxlKysiLnNhbWUtcHJvcC1kaXN0aW5jdC1jaGVja2VkLXByb29mLXZhcmlhbnRzLnRzdiIpIChTdHJpbmcuaW50ZXJjYWxhdGUgIlxuIiBwcm9vZlZhcmlhbnQudG9MaXN0KysiXG4iKQogIGxldCBmcmVzaOKGkExlYW4uRW52aXJvbm1lbnQucmVwbGF5IGFkZCAob3JpZy5zZXRNYWluTW9kdWxlIG91dC50b05hbWUpCiAgbGV0IG11dCBjczpBcnJheSBDb25zdGFudEluZm86PSNbXQogIGZvciAobixjaSkgaW4gYWRkLnRvTGlzdCBkbwogICAgbGV0IHNvbWUgZ290Oj1mcmVzaC50b0tlcm5lbEVudi5maW5kPyBuIHwgc3RvcCBzISJub3QgY2hlY2tlZDoge259IgogICAgdW5sZXNzIHNhbWUgZ290IGNpIGRvIHN0b3AgcyEiY2hhbmdlZCBhZnRlciByZXBsYXkge259IgogICAgaWYgZ290LnZhbHVlPyAoYWxsb3dPcGFxdWU6PXRydWUpIT1jaS52YWx1ZT8gKGFsbG93T3BhcXVlOj10cnVlKSB0aGVuIHN0b3AgcyEicHJvb2YvYm9keSBjaGFuZ2VkIHtufSIKICAgIGNzOj1jcy5wdXNoIGdvdAogIGxldCBtZDpNb2R1bGVEYXRhOj17aXNNb2R1bGU6PWZhbHNlLGltcG9ydHM6PWltcG9ydHMsY29uc3ROYW1lczo9Y3MubWFwICjCty5uYW1lKSxjb25zdGFudHM6PWNzLGV4dHJhQ29uc3ROYW1lczo9I1tdLGVudHJpZXM6PSNbXX0KICBzYXZlTW9kdWxlRGF0YSDin6hmaWxl4p+pIG91dC50b05hbWUgbWQKICBJTy5wcmludGxuIHMhIlNUT0NLX0tFUk5FTF9SRVBMQVlfRE9fQ0hFQ0tfVFJVRSB7Y3Muc2l6ZX0iCiAgSU8ucHJpbnRsbiBzISJPUklHSU5BTF9SRVFVSVJFRCB7c2Vlbi50b0xpc3QubGVuZ3RofSBBRERFRCB7YWRkLnNpemV9IEVYQUNUX0JBU0VfQ09NUEFSRUQge2NvbXBhcmlzb25zLnNpemV9IgoKICBwdXJlIChmcmVzaCxpbXBvcnRzKQoKLy0tIFJlYWQgb25seSB0aGUgdjEyNSBhY3R1YWwgY2hlY2tlZCBvcmlnaW5hbCBwYXltZW50IGRlZmluaXRpb24uIE9sZCBQMSBzZWxlY3RvciBhbmQgYWNjZXB0ZWQgZnJlZSBwaHlzaWNhbCBtb2R1bGVzIGFyZSBpbXBvcnRlZCBleGFjdGx5LCBuZXZlciByZWdlbmVyYXRlZC4gLS8KcHVibGljIHVuc2FmZSBkZWYgbWFpbiAoYXJnczpMaXN0IFN0cmluZyk6SU8gVW5pdDo9ZG8KIGxldCBbcGFyZW50cyxwcm92aWRlck1vZHVsZXMscm9vdHMsYmFzZU5hbWVzLG9iakRpcixvdXRNb2Qsb3V0UmF3LGluZGV4RmlsZV06PWFyZ3MgfCBIM1N1YnNldC5zdG9wICJwYXJlbnRzIHByb3ZpZGVyTW9kdWxlcyByb290cyBrbm93bkJhc2VOYW1lcyBleGFjdERvbm9ycyBvdXRNb2R1bGUgb3V0UmF3IGluZGV4RmlsZSIKIGxldCBtdXQgcm93czpBcnJheSBTdHJpbmc6PSNbXQogbGV0IG11dCBuYW1lczpOYW1lU2V0Oj17fQogZm9yIG0gaW4gSDNTdWJzZXQubGluZXMgKOKGkElPLkZTLnJlYWRGaWxlIHByb3ZpZGVyTW9kdWxlcykgZG8KICAgbGV0IHBhdGg6PVN5c3RlbS5GaWxlUGF0aC5tayAob2JqRGlyKysiLyIrK20rKyIub2xlYW4iKQogICBsZXQgKG1kLHJlZynihpByZWFkTW9kdWxlRGF0YSBwYXRoCiAgIGZvciBjaSBpbiBtZC5jb25zdGFudHMgZG8KICAgICByb3dzOj1yb3dzLnB1c2ggKGNpLm5hbWUudG9TdHJpbmcgKGVzY2FwZTo9ZmFsc2UpKysiXHQiKyttKQogICAgIG5hbWVzOj1uYW1lcy5pbnNlcnQgY2kubmFtZQogICBsZXQgXzo9cmVnCiBJTy5GUy53cml0ZUZpbGUgaW5kZXhGaWxlIChTdHJpbmcuaW50ZXJjYWxhdGUgIlxuIiByb3dzLnRvTGlzdCsrIlxuIikKIGxldCBkZXNpcmVkOj1IM1N1YnNldC5saW5lcyAo4oaQSU8uRlMucmVhZEZpbGUgcm9vdHMpCiB1bmxlc3MgZGVzaXJlZC5sZW5ndGg9PTEgJiYgZGVzaXJlZC5hbGwgKGZ1biB4PT5uYW1lcy5jb250YWlucyB4LnRvTmFtZSkgZG8gSDNTdWJzZXQuc3RvcCAib25lIGV4YWN0IG9yaWdpbmFsIG5hdGl2ZSBwYXltZW50IGRlZmluaXRpb24gbm90IGluIHZlcmlmaWVkIHJhdyBkb25vciIKIGxldCAoZnJlc2gsXynihpBzZWxlY3RBY3R1YWxPcmlnaW5hbEhpZ2hJbnRvT25lRXhpc3RpbmdOYXRpdmVBbmNob3IgW3BhcmVudHMsaW5kZXhGaWxlLHJvb3RzLGJhc2VOYW1lcyxvYmpEaXIsb3V0TW9kLG91dFJhd10KIGxldCBtdXQgdG9kbzpMaXN0IE5hbWU6PWRlc2lyZWQubWFwIFN0cmluZy50b05hbWUKIGxldCBtdXQgc2VlbjpOYW1lU2V0Oj17fQogbGV0IG11dCBheDpOYW1lU2V0Oj17fQogd2hpbGUgIXRvZG8uaXNFbXB0eSBkbwogICBsZXQgbmFtZTo9dG9kby5oZWFkITt0b2RvOj10b2RvLnRhaWwhCiAgIGlmIHNlZW4uY29udGFpbnMgbmFtZSB0aGVuIGNvbnRpbnVlCiAgIHNlZW46PXNlZW4uaW5zZXJ0IG5hbWUKICAgbGV0IHNvbWUgY2k6PWZyZXNoLnRvS2VybmVsRW52LmZpbmQ/IG5hbWUgfCBIM1N1YnNldC5zdG9wIHMhIm1pc3Npbmcgb3JpZ2luYWwgc2VsZWN0ZWQgZXhhY3QgZGVjbGFyYXRpb24ge25hbWV9IgogICBtYXRjaCBjaSB3aXRoCiAgIHwuYXhpb21JbmZvIF89PmF4Oj1heC5pbnNlcnQgbmFtZQogICB8LmluZHVjdEluZm8geD0+dG9kbzo9eC5jdG9ycysrdG9kbwogICB8Xz0+cHVyZSAoKQogICB0b2RvOj1jaS5nZXRVc2VkQ29uc3RhbnRzQXNTZXQudG9MaXN0Kyt0b2RvCiBsZXQgYXhpb21zOj1heC50b0xpc3QKIHVubGVzcyBheGlvbXMuYWxsIChmdW4geD0+eD09YHByb3BleHQgfHwgeD09YENsYXNzaWNhbC5jaG9pY2UgfHwgeD09YFF1b3Quc291bmQpIGRvIEgzU3Vic2V0LnN0b3AgcyEibm9uc3RhbmRhcmQgYWN0dWFsIHNlbGVjdGVkIGF4aW9tIHtheGlvbXN9IgogSU8ucHJpbnRsbiBzISJBQ1RVQUxfU0VMRUNURURfTkFUSVZFX1BPU1RQUklWQVRFX0RFRklOSVRJT05fU1RPQ0szIHtheGlvbXN9OyB2aXNpdGVkIHtzZWVuLnRvTGlzdC5sZW5ndGh9Igo=', 'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.audit.lean': 'aW1wb3J0IEV2ZXJ5QWN0dWFsRnJlZVJlZ3VsYXJQb3NpdGl2ZVByaXZhdGVSYXdSYW5rVGVzdEdpdmVzVGhlVHJ1ZUFic3RyYWN0VW5jdXRBbmRSZXN0cmljdGVkU2VuZGVyUmVjZWl2ZXJQYXltZW50c0ZvclRoZUNvbW1vbk5hdGl2ZUZ1bGxSQ29uc3VtZXJEZWMyOApuYW1lc3BhY2UgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAKb3BlbiBNYXRyaXggTXZQb2x5bm9taWFsIE1vZHVsZSBMaW5lYXJNYXAgU3VibW9kdWxlIFNldApvcGVuIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWxBbGxVbnJvdW5kZWREZWRpY2F0ZWRBbmRTaGFyZWRCaWxsc0RlYzI4Cm9wZW4gc2NvcGVkIEJpZ09wZXJhdG9ycyBDbGFzc2ljYWwKc2V0X29wdGlvbiBhdXRvSW1wbGljaXQgZmFsc2UKbm9uY29tcHV0YWJsZSBzZWN0aW9uCmV4YW1wbGUKICAgIHtCIHUgZiBFIGQgbSBwIHMgazrihJV9KGRpbTpCPWQrdSkobWFzczpFPW0qZCtzKShvcmQ6RmluIEXiiYNSZWFsNjExME91dHB1dHMxNjA2IChCKzEpIGYpCiAgICAoc25kOkZpbiAobSsxKeKGkkZpbiAoQisxKSkocHJzOkZpbiBw4oaSRmluIG3ihpJGaW4gKEIrMSkpKGV4dHJhOkZpbiBt4oaSRmluIChCKzEpKQogICAgKHY6RmluIChCKzEp4oaS4oSCKShyYXc6VTJDdXRSYXcxMzE0IEIgdSBm4oaS4oSCKQogICAgKGdvb2Q6bmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpIHNuZCBwcnMgZXh0cmEgdiBrIHJhdyk6CiAgICBsZXQgSzo9ZnVuIGk6RmluIChtKzEpPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHNuZCBpKQogICAgbGV0IFc6PWZ1biAoeTpVbml04oqVRmluIHApKGo6RmluIG0pPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKFN1bS5lbGltIChmdW4gXz0+ZXh0cmEgaikgKGZ1biBoPT5wcnMgaCBqKSB5KQogICAgKOKIgGksZmlucmFuayDihIIgKEsgaSk9ZCniiKco4oiAeSBqLGZpbnJhbmsg4oSCIChXIHkgaik9ZCniiKco4qiGaSxLIGkpPeKKpOKIpwogICAgbmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IChkLXMpIGsgcyAwIEsgVzo9bmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZUdvb2RSYXdHaXZlc0FsbFRydWVQaHlzaWNhbFBheW1lbnRzQW5kRXhhY3RPd25lckRpbWVuc2lvbnNGb3JUaGVDb21tb25BbGxSYW5rTWFya0NvbnN1bWVyRGVjMjggZGltIG1hc3Mgb3JkIHNuZCBwcnMgZXh0cmEgdiByYXcgZ29vZAojcHJpbnQgYXhpb21zIG5hdGl2ZUZyZWVBY3R1YWxQb3NpdGl2ZVByaXZhdGVHb29kUmF3R2l2ZXNBbGxUcnVlUGh5c2ljYWxQYXltZW50c0FuZEV4YWN0T3duZXJEaW1lbnNpb25zRm9yVGhlQ29tbW9uQWxsUmFua01hcmtDb25zdW1lckRlYzI4CmVuZAplbmQgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAK', 'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.lean': 'aW1wb3J0IEF0QW5BY3R1YWxGdWxsRnJlZVByaXZhdGVSYXdXaXRoQWxsUmFua1Rlc3RzRXZlcnlUcnVlQ3V0UmVjZWl2ZXJBbmRTdXJ2aXZpbmdQaHlzaWNhbFNlbmRlcklzUmVjb3ZlcmVkV2l0aE5vRXh0cmFHZW9tZXRyeURlYzI4CmltcG9ydCBTZWxlY3RlZE9yaWdpbmFsTmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50RGVmaW5pdGlvbk9uRXhhY3RGcmVlUGh5c2ljYWxTdGFnZXNEZWMyOQoKbmFtZXNwYWNlIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCm9wZW4gTWF0cml4IE12UG9seW5vbWlhbCBNb2R1bGUgTGluZWFyTWFwIFN1Ym1vZHVsZSBTZXQKb3BlbiBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsQWxsVW5yb3VuZGVkRGVkaWNhdGVkQW5kU2hhcmVkQmlsbHNEZWMyOApvcGVuIHNjb3BlZCBCaWdPcGVyYXRvcnMgQ2xhc3NpY2FsCnNldF9vcHRpb24gYXV0b0ltcGxpY2l0IGZhbHNlCm5vbmNvbXB1dGFibGUgc2VjdGlvbgoKLy0tIE9uY2UgdGhlIGFjdHVhbCByYXcgaGFzIHRoZSB0cnVlIHJhbmsgYmlsbHMsIHRoZSBwaHlzaWNhbCBwYXltZW50cwpyZXF1aXJlZCBieSB0aGUgQ09NTU9OIHBvc2l0aXZlLXByaXZhdGUgbmF0aXZlIGZpbmFsIHByb29mIGZvbGxvdy4KRXZlcnkgdHJ1ZSBzdXJ2aXZvciBoYXMgYSB3aG9sZSBuYXRpdmUgc3RhY2sgcHJlaW1hZ2UsIHNvIGl0cyBkaW1lbnNpb24KaXMgYm91bmRlZCBieSB0aGF0IGV4YWN0IHN0YWNrJ3Mga2VybmVsIGFuZCBhbGwgc3Vydml2aW5nIGRpcmVjdGlvbnMKZ2l2ZSB0aGUgb3JpZ2luYWwgbGFzdC9zaGFyZWQgYXVnbWVudGF0aW9uLiBTZW5kZXIgaW5pdGlhbCByYW5rIGFuZApldmVyeSBwcml2YXRlIHJhbmsgYXJlIHJldGFpbmVkIHNlcGFyYXRlbHkuIC0vCnRoZW9yZW0gbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZUdvb2RSYXdHaXZlc0FsbFRydWVQaHlzaWNhbFBheW1lbnRzQW5kRXhhY3RPd25lckRpbWVuc2lvbnNGb3JUaGVDb21tb25BbGxSYW5rTWFya0NvbnN1bWVyRGVjMjgKICAgIHtCIHUgZiBFIGQgbSBwIHMgazrihJV9KGRpbTpCPWQrdSkobWFzczpFPW0qZCtzKShvcmQ6RmluIEXiiYNSZWFsNjExME91dHB1dHMxNjA2IChCKzEpIGYpCiAgICAoc25kOkZpbiAobSsxKeKGkkZpbiAoQisxKSkocHJzOkZpbiBw4oaSRmluIG3ihpJGaW4gKEIrMSkpKGV4dHJhOkZpbiBt4oaSRmluIChCKzEpKQogICAgKHY6RmluIChCKzEp4oaS4oSCKShyYXc6VTJDdXRSYXcxMzE0IEIgdSBm4oaS4oSCKQogICAgKGdvb2Q6bmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpIHNuZCBwcnMgZXh0cmEgdiBrIHJhdyk6CiAgICBsZXQgSzo9ZnVuIGk6RmluIChtKzEpPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHNuZCBpKQogICAgbGV0IFc6PWZ1biAoeTpVbml04oqVRmluIHApKGo6RmluIG0pPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKFN1bS5lbGltIChmdW4gXz0+ZXh0cmEgaikgKGZ1biBoPT5wcnMgaCBqKSB5KQogICAgKOKIgGksZmlucmFuayDihIIgKEsgaSk9ZCniiKco4oiAeSBqLGZpbnJhbmsg4oSCIChXIHkgaik9ZCniiKco4qiGaSxLIGkpPeKKpOKIpwogICAgbmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IChkLXMpIGsgcyAwIEsgVzo9YnkKICBjbGFzc2ljYWwKICBpbnRybyBLIFcKICBsZXQgVjo9RmluIEXihpLihIIKICBsZXQgRCAoeTpVbml04oqVRmluIHApOlN1Ym1vZHVsZSDihIIgVjo94qiGaixXIHkgagogIGxldCBCMDpTdWJtb2R1bGUg4oSCIChGaW4gKG0rMSnihpJWKTo9U3VibW9kdWxlLnBpIFNldC51bml2IEviipMo4oiRaTpGaW4gKG0rMSksKExpbmVhck1hcC5wcm9qIGk6KEZpbiAobSsxKeKGklYp4oaS4oKXW+KEgl1WKSkua2VyCiAgbGV0IFo6PUIw4oqT4qiFaDpGaW4gcCwoRCAoLmluciBoKSkuY29tYXAgKExpbmVhck1hcC5wcm9qIDApCiAgbGV0IFUnOj1uYXRpdmVGcmVlQWN0dWFsVHJ1ZVJlc3RyaWN0ZWRQaHlzaWNhbFNlbmRlckRlYzI4IG9yZCBzbmQgcHJzIHYgcmF3CiAgbGV0IFQ6PShuYXRpdmVGcmVlQWN0dWFsQWxsUG9zaXRpdmVQcml2YXRlU3RhY2tQb2x5bm9taWFsRGVjMjggKHU6PXUpIChmOj1mKSBzbmQgcHJzIHYpLm1hcCAoZXZhbCByYXcpCiAgbGV0IFI6PW5hdGl2ZUZyZWVBY3R1YWxTdGFja1NlbmRlclByb2plY3Rpb25EZWMyOCAocDo9cCkgKG06PW0pIChCOj1CKQogIGxldCBGOj1uYXRpdmVGcmVlQWN0dWFsQWxsU2VuZGVyUGh5c2ljYWxSZWFkRnJvbVdob2xlUHJpdmF0ZVN0YWNrRGVjMjggKHA6PXApIG9yZCBzbmQgdiByYXcKICBsZXQgUzo9KG5hdGl2ZUZyZWVBY3R1YWxHcmFwaERlYzI4ICh1Oj11KSAoZjo9Zikgc25kIHYpLm1hcCAoZXZhbCByYXcpCiAgaGF2ZSBWZGltOmZpbnJhbmsg4oSCIFY9bSpkK3M6PWJ5IHJ3IFtNb2R1bGUuZmlucmFua19waSxGaW50eXBlLmNhcmRfZmluLG1hc3NdCiAgb2J0YWluIOKfqG9udG9TLG9udG9QLG9udG9FLHNlbmQscHJpdixleHRyYVJhbmssc3RhY2tSYW5rLGRpcnPin6k6PWdvb2QKICBoYXZlIGtkIChpOkZpbiAobSsxKSk6ZmlucmFuayDihIIgKEsgaSk9ZDo9bmF0aXZlRnJlZUV4YWN0UG9sYXJEaW1lbnNpb25Gcm9tT3JpZ2luYWxBbmNob3JPbnRvRGVjMjggZGltIG9yZCB2IHJhdyAoc25kIGkpIChvbnRvUyBpKQogIGNoYW5nZSAobSsxKSoodSsxKStF4omkUy5yYW5rIGF0IHNlbmQKICBoYXZlIHBhaWRTOlMucmFuaz0obSsxKSoodSsxKStmaW5yYW5rIOKEgiDihpEoRmluc2V0LnVuaXYuc3VwIEspOj0KICAgIG5hdGl2ZUZyZWVPcmlnaW5hbEdyYXBoUmFua0V4YWN0bHlCb3R0b21Pd25lckFuY2hvckJpbGxQbHVzVGhlU2FtZVBoeXNpY2FsU3VtRGVjMjggb3JkIHNuZCB2IHJhdyBvbnRvUwogIGhhdmUgd2hvbGU6KOKohmksSyBpKT3iiqQ6PWJ5CiAgICBydyBb4oaQRmluc2V0LnN1cF91bml2X2VxX2lTdXBdCiAgICBhcHBseSBTdWJtb2R1bGUuZXFfb2ZfbGVfb2ZfZmlucmFua19sZSBsZV90b3AKICAgIHJ3IFtmaW5yYW5rX3RvcCxNb2R1bGUuZmlucmFua19waSxGaW50eXBlLmNhcmRfZmluXQogICAgb21lZ2EKICBoYXZlIEJkaW06ZmlucmFuayDihIIgQjA9ZC1zOj0KICAgIFJlY3Rhbmd1bGFySDMuR2FsZS5BbGxUcnVlUmF3VW5yb3VuZGVkQmVmb3JlU3BlY3RydW1EZWMyOC5hbGxfb3JpZ2luYWxfc2VuZGVyX3BsYW5lc19vZl9kaW1lbnNpb25fZF9yZWFsbHlfc3Bhbm5pbmdfdGhlX3Vucm91bmRlZF9hbWJpZW50X3BheV90aGVfbGl0ZXJhbF96ZXJvX3N1bV9ub2RhbF9zZW5kZXJfZGltZW5zaW9uX2RlYzI4IFZkaW0gSyBrZCB3aG9sZQogIGhhdmUgcmVjb3ZlclAgKGg6RmluIHApOj0KICAgIG5hdGl2ZUZyZWVBY3R1YWxPbmVSZWNlaXZlckZ1bGxDb2x1bW5SYW5rUmVjb3ZlcnNJdHNPcmlnaW5hbE93bmVyRGltZW5zaW9uc0FuZFRydWVEaXJlY3RTdW1EZWMyOCBkaW0gb3JkIChwcnMgaCkgdiByYXcgKG9udG9QIGgpIChwcml2IGgpCiAgaGF2ZSByZWNvdmVyRTo9CiAgICBuYXRpdmVGcmVlQWN0dWFsT25lUmVjZWl2ZXJGdWxsQ29sdW1uUmFua1JlY292ZXJzSXRzT3JpZ2luYWxPd25lckRpbWVuc2lvbnNBbmRUcnVlRGlyZWN0U3VtRGVjMjggZGltIG9yZCBleHRyYSB2IHJhdyBvbnRvRSBleHRyYVJhbmsKICBoYXZlIHdkICh5OlVuaXTiipVGaW4gcCkgKGo6RmluIG0pOmZpbnJhbmsg4oSCIChXIHkgaik9ZDo9YnkKICAgIHJjYXNlcyB5IHdpdGgg4p+o4p+pfGgKICAgIMK3IGV4YWN0IHJlY292ZXJFLjEgagogICAgwrcgZXhhY3QgKHJlY292ZXJQIGgpLjEgagogIGhhdmUgZEV4dHJhOmZpbnJhbmsg4oSCIChEICguaW5sICgpKSk9bSpkOj1ieQogICAgY2hhbmdlIGZpbnJhbmsg4oSCIOKGpSjiqIZqOkZpbiBtLG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoZXh0cmEgaikpPW0qZAogICAgcncgW+KGkEZpbnNldC5zdXBfdW5pdl9lcV9pU3VwXQogICAgZXhhY3QgcmVjb3ZlckUuMi4xCiAgaGF2ZSBxZGltOmZpbnJhbmsg4oSCIChW4qe4RCAoLmlubCAoKSkpPXM6PWJ5CiAgICBoYXZlIGNudDo9KEQgKC5pbmwgKCkpKS5maW5yYW5rX3F1b3RpZW50X2FkZF9maW5yYW5rCiAgICBvbWVnYQogIGhhdmUgaW5qIChoOkZpbiBwKTpGdW5jdGlvbi5JbmplY3RpdmUgKChuYXRpdmVGcmVlQWN0dWFsR3JhcGhEZWMyOCAodTo9dSkgKGY6PWYpIChwcnMgaCkgdikubWFwIChldmFsIHJhdykpLm11bFZlYzo9CiAgICAocmVjb3ZlclAgaCkuMi4yLjEKICBoYXZlIFVlcTriiIBNLE3iiIhVJ+KGlCjiiIBpLE0gaeKIiG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoc25kIGkpKeKIpyjiiJFpLE0gaSk9MOKIpwogICAgICDiiIBoOkZpbiBwLE0gMOKIiEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaikpOj0KICAgIG5hdGl2ZUZyZWVBY3R1YWxUcnVlUmVzdHJpY3RlZFBoeXNpY2FsU2VuZGVyTWVtYmVyc2hpcERlYzI4IG9yZCBzbmQgcHJzIHYgcmF3CiAgb2J0YWluIOKfqG1hcHMsXyxf4p+pOj1uYXRpdmVGcmVlQWN0dWFsUGh5c2ljYWxTdGFja0tlcm5lbE1hcHNBbmRJbmplY3RzSW50b0l0c0dlbnVpbmVQb3N0UHJpdmF0ZVNlbmRlcldpdGhvdXRBbnlFeHRyYVJlY2VpdmVySHlwb3RoZXNpc0RlYzI4CiAgICAgIG9yZCBzbmQgcHJzIHYgcmF3IGluaiBVJyBVZXEgcmZsCiAgbGV0IHJ1bjpULm11bFZlY0xpbi5rZXLihpLigpdb4oSCXVUnOj0oRi5jb21wIFQubXVsVmVjTGluLmtlci5zdWJ0eXBlKS5jb2RSZXN0cmljdCBVJyAoZnVuIFcwPT5tYXBzIFcwLnZhbCBXMC5wcm9wZXJ0eSkKICBoYXZlIG9udG86RnVuY3Rpb24uU3VyamVjdGl2ZSBydW46PWJ5CiAgICBpbnRybyBNCiAgICBvYnRhaW4g4p+oVzAsa2UsZXHin6k6PW5hdGl2ZUZyZWVBY3R1YWxFdmVyeVRydWVQb3N0UHJpdmF0ZVBoeXNpY2FsU2VuZGVySGFzQW5FeGFjdFdob2xlTmF0aXZlU3RhY2tLZXJuZWxQcmVpbWFnZURlYzI4CiAgICAgIG9yZCBzbmQgcHJzIHYgcmF3IE0udmFsIE0ucHJvcGVydHkKICAgIGV4YWN0IOKfqOKfqFcwLGtl4p+pLFN1YnR5cGUuZXh0IGVx4p+pCiAgaGF2ZSBsZVU6ZmlucmFuayDihIIgVSfiiaRmaW5yYW5rIOKEgiBULm11bFZlY0xpbi5rZXI6PUxpbmVhck1hcC5maW5yYW5rX2xlX2ZpbnJhbmtfb2Zfc3VyamVjdGl2ZSBvbnRvCiAgY2hhbmdlIEZpbnR5cGUuY2FyZCAoTmF0aXZlRnJlZUFsbFByaXZhdGVTdGFja0NvbHNEZWMyOCBwIG0gQikta+KJpFQucmFuayBhdCBzdGFja1JhbmsKICBoYXZlIGNudDo9VC5tdWxWZWNMaW4uZmlucmFua19yYW5nZV9hZGRfZmlucmFua19rZXIKICBjaGFuZ2UgVC5yYW5rK2ZpbnJhbmsg4oSCIFQubXVsVmVjTGluLmtlcj1maW5yYW5rIOKEgiAoTmF0aXZlRnJlZUFsbFByaXZhdGVTdGFja0NvbHNEZWMyOCBwIG0gQuKGkuKEgikgYXQgY250CiAgcncgW01vZHVsZS5maW5yYW5rX2ZpbnR5cGVfZnVuX2VxX2NhcmRdIGF0IGNudAogIGhhdmUgcGFpZDpmaW5yYW5rIOKEgiBVJ+KJpGs6PWJ5IG9tZWdhCiAgaGF2ZSBzYW1lWjpVJz1aOj1ieQogICAgY2hhbmdlIChTdWJtb2R1bGUucGkgU2V0LnVuaXYgS+KKkyjiiJFpOkZpbiAobSsxKSwoTGluZWFyTWFwLnByb2ogaTooRmluIChtKzEp4oaSVinihpLigpdb4oSCXVYpKS5rZXIp4oqTCiAgICAgICjiqIVoOkZpbiBwLChGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHBycyBoIGopKSkuY29tYXAgKExpbmVhck1hcC5wcm9qIDApKT0KICAgICAgQjDiipPiqIVoOkZpbiBwLCjiqIZqOkZpbiBtLG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaikpLmNvbWFwIChMaW5lYXJNYXAucHJvaiAwKQogICAgc2ltcCBvbmx5IFtGaW5zZXQuc3VwX3VuaXZfZXFfaVN1cF0KICBoYXZlIHpkOmZpbnJhbmsg4oSCIFriiaRrOj1ieSBydyBb4oaQc2FtZVpdO2V4YWN0IHBhaWQKICByZWZpbmUg4p+oa2Qsd2Qsd2hvbGUsP1/in6kKICBjaGFuZ2UgZmlucmFuayDihIIgQjDiiaRkLXMg4oinIGZpbnJhbmsg4oSCIFriiaRrIOKIpyBz4omkZmlucmFuayDihIIgKFbip7hEICguaW5sICgpKSniiKcKICAgICAo4oiAeSBnLCjiiIBqLGcgauKIiFcgeSBqKeKGkijiiJFqLGcgaik9MOKGkuKIgGosZyBqPTAp4oinCiAgICAgKOKIgE06WixN4omgMOKGknNwYW4g4oSCIChTZXQucmFuZ2UgTS52YWwp4oqURCAoLmlubCAoKSk94oqkKQogIHJlZmluZSDin6hCZGltLmxlLHpkLHFkaW0uZ2UsP18sP1/in6kKICDCtyBpbnRybyB5CiAgICByY2FzZXMgeSB3aXRoIOKfqOKfqXxoCiAgICDCtyBleGFjdCByZWNvdmVyRS4yLjIuMgogICAgwrcgZXhhY3QgKHJlY292ZXJQIGgpLjIuMi4yCiAgwrcgaW50cm8gTSBuegogICAgaGF2ZSBtdTpNLnZhbOKIiFUnOj1ieSBydyBbc2FtZVpdO2V4YWN0IE0ucHJvcGVydHkKICAgIGhhdmUgbm9uOk0udmFs4omgMDo9ZnVuIGg9Pm56IChTdWJ0eXBlLmV4dCBoKQogICAgb2J0YWluIOKfqFcwLGtlLGVx4p+pOj1uYXRpdmVGcmVlQWN0dWFsRXZlcnlUcnVlUG9zdFByaXZhdGVQaHlzaWNhbFNlbmRlckhhc0FuRXhhY3RXaG9sZU5hdGl2ZVN0YWNrS2VybmVsUHJlaW1hZ2VEZWMyOCBvcmQgc25kIHBycyB2IHJhdyBNLnZhbCBtdQogICAgaGF2ZSBudzpXMOKJoDA6PWJ5CiAgICAgIGludHJvIHoKICAgICAgYXBwbHkgbm9uCiAgICAgIHJ3IFvihpBlcSx6LG1hcF96ZXJvXQogICAgcmNhc2VzIGRpcnMgVzAgbncgd2l0aCDin6hxLGJhZOKfqXxyYW5rCiAgICDCtyBleGFjdCBGYWxzZS5lbGltIChiYWQgKGNvbmdyRnVuIChMaW5lYXJNYXAubWVtX2tlci5tcCBrZSkgcSkpCiAgICDCtyBoYXZlIHBoeXNpY2FsOj1uYXRpdmVGcmVlRXZlcnlBY3R1YWxBdWdtZW50ZWRGdWxsUm93UmFua1BheXNUaGVTYW1lT3duZXJEaXJlY3Rpb25zQW5kUmVjZWl2ZXJTdW1EZWMyOCBvcmQgZXh0cmEgc25kIHYgcmF3IChSIFcwKSByYW5rCiAgICAgIGNoYW5nZSBzcGFuIOKEgiAoU2V0LnJhbmdlIChGIFcwKSniipQoRmluc2V0LnVuaXYuc3VwIChmdW4gajpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChleHRyYSBqKSkpPeKKpCBhdCBwaHlzaWNhbAogICAgICBydyBbZXEsRmluc2V0LnN1cF91bml2X2VxX2lTdXBdIGF0IHBoeXNpY2FsCiAgICAgIGV4YWN0IHBoeXNpY2FsCgplbmQKZW5kIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCg=='}.items():(q/n).write_bytes(base64.b64decode(b64,validate=True))
base_names={x.stem for r in [cap/'base'/'raw',R] for x in r.glob('*.olean')}
base_names|=set((cap/'PHYSICAL-ALL-4441-STANDARD-MODULES.txt').read_text().splitlines())
old='SelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29'
assert H((R/(old+'.olean')).read_bytes())=='4c0395454c24913f20c50ec91c09d72adf5ac7f7f1dc5551e0c5a52d3d72c81f'
(q/'actual-exact-direct-parents.txt').write_text(old+'\n')
(q/'known-exact-base-names.txt').write_text('\n'.join(sorted(base_names))+'\n')
(q/'actual-v125-only-donor-modules.txt').write_text(m+'\n')
(R/'ACTUAL-V125-ORIGINAL-NATIVE-POSTPRIVATE-DEFINITION-PIN.json').write_text(json.dumps({'actual_immutable_donor':pin,'actual_exact_definition_source_sha256':'6b97f7fa24354e489732ddbd9f17a7210f7b79b9cad442c2f8a5086a53226c20','only_new_selected_original_def':'RectangularH3.Gale.ActualAllUnroundedDedicatedAndSharedBillsDec28.nativePostprivateRosterPaymentsDec28','rerun_original_proof':False},indent=2)+'\n')
print('EXACT_V125_ORIGINAL_RAW_FOR_ONE_DEFINITION',pin['raw_sha256'],flush=True)

EXACT_V125_ONLY_DONOR

Q="$CAP/positive-stage9-exact-v125"
Sel=SelectedOriginalNativePostprivateRosterPaymentDefinitionOnExactFreePhysicalStagesDec29
Stage9=EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28
cp "$Q/Select$Sel.lean" "$Q/Audit$Sel.lean" .
export H3_VERIFIED_REAL_PROVIDERS="$LEAN_PATH"
if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "Select$Sel.lean" "$Q/actual-exact-direct-parents.txt" "$Q/actual-v125-only-donor-modules.txt" "$Q/EXACT-ONE-ORIGINAL-NATIVE-POSTPRIVATE-ROOT.txt" "$Q/known-exact-base-names.txt" "$Q/donor" "$Sel" "$Sel.olean" "$Q/provider-index.tsv" > "$Sel-REPLAY.log" 2>&1;then tail -80 "$Sel-REPLAY.log";exit 92;fi
if ! /usr/bin/time -v timeout 300 "$fixed_bin/leanchecker" -v "$Sel" > "$Sel-INDEPENDENT-K.log" 2>&1;then tail -80 "$Sel-INDEPENDENT-K.log";exit 93;fi
if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "Audit$Sel.lean" > "$Sel-TYPE-AXIOMS.log" 2>&1;then tail -80 "$Sel-TYPE-AXIOMS.log";exit 94;fi
python3 - "$Sel" <<'EXACT_SELECTED_DEF_RECEIPT'
from pathlib import Path
import json,sys,re
m=sys.argv[1];root='RectangularH3.Gale.ActualAllUnroundedDedicatedAndSharedBillsDec28.nativePostprivateRosterPaymentsDec28'
want=Path(m+'.olean.selected.tsv').read_text().splitlines()
assert len(want)>=1 and len(want)<=20 and any(x.split('\t')[1]==root for x in want)
stock=Path(m+'-REPLAY.log').read_text();assert f'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE {len(want)}' in stock and 'ACTUAL_SELECTED_NATIVE_POSTPRIVATE_DEFINITION_STOCK3' in stock and 'Exit status: 0' in stock
k=Path(m+'-INDEPENDENT-K.log').read_text();assert 'replaying '+m in k and 'Exit status: 0' in k
au=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'Exit status: 0' in au and 'sorryAx' not in au
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",au,re.S)
empty=re.findall(r"'([^']+)' does not depend on any axioms",au)
assert len(rows)+len(empty)==1
if rows:
 assert rows[0][0]==root
 ax=[x.strip() for x in rows[0][1].split(',') if x.strip()]
else:
 assert empty==[root];ax=[]
assert set(ax)<={'propext','Classical.choice','Quot.sound'}
src=Path('Audit'+m+'.lean').read_text();assert len(re.findall(r'^example\b',src,re.M))==1 and ' := rfl' in src
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_original_definition_body_example_rfl':1,'original_full_CI_unchanged_stock_doCheck':True,'axioms':{root:ax},'selected_declarations':len(want),'old_accepted_proof_replayed':False},indent=2)+'\n')
EXACT_SELECTED_DEF_RECEIPT
return_new_stage9() {
 local name="$1" stem="$2" d="$W/$1.new-receipt" a
 mkdir "$d"
 cp "$stem.olean" "$stem-EXACT-TYPES-AXIOMS.json" CAPSULE-PIN.txt ACTUAL-V125-ORIGINAL-NATIVE-POSTPRIVATE-DEFINITION-PIN.json REUSED-ACTUAL-SELECTED-P1-STAGE8.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-7.json "$Q/stage9-source-only-receipt.json" standard-facets.log "$d/"
 if [[ "$stem" == "$Sel" ]];then
   cp "Select$Sel.lean" "Audit$Sel.lean" "$Sel-REPLAY.log" "$Sel-TYPE-AXIOMS.log" "$Sel-INDEPENDENT-K.log" "$Sel.olean.selected.tsv" "$Sel.olean.compared.tsv" "$Sel.olean.physically-read.txt" "$Sel.olean.same-prop-distinct-checked-proof-variants.tsv" "$d/"
 else
   cp "$stem.lean" "$stem.audit.lean" "$stem-STRICT.log" "$stem-TYPE-AXIOMS.log" "$stem-INDEPENDENT-K.log" "$d/"
 fi
 a="$W/$name.tar.xz"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r x;do sha256sum "$x";done > "$W/$name.sums";cp "$W/$name.sums" SHA256SUMS;tar -cJf "$a" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n'))
 emit_verified_return "$a" "$(basename "$a")"
}
return_new_stage9 H3-Actual-Selected-One-Previously-Checked-Original-Native-Postprivate-Payment-Definition-On-The-Exact-Free-Physical-Chain-Dec29 "$Sel"
cp "$Q/$Stage9.lean" "$Q/$Stage9.audit.lean" .
if ! /usr/bin/time -v timeout 330 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$Stage9.olean" "$Stage9.lean" > "$Stage9-STRICT.log" 2>&1;then tail -140 "$Stage9-STRICT.log";exit 96;fi
if ! /usr/bin/time -v timeout 360 "$fixed_bin/leanchecker" -v "$Stage9" > "$Stage9-INDEPENDENT-K.log" 2>&1;then tail -140 "$Stage9-INDEPENDENT-K.log";exit 97;fi
if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "$Stage9.audit.lean" > "$Stage9-TYPE-AXIOMS.log" 2>&1;then tail -140 "$Stage9-TYPE-AXIOMS.log";exit 98;fi
python3 - "$Stage9" <<'EXACT_STAGE9_AUDIT'
from pathlib import Path
import re,sys,json
m=sys.argv[1];audit=Path(m+'.audit.lean').read_text();names=re.findall(r'^#print axioms (\w+)',audit,re.M);assert len(names)==1 and len(re.findall(r'^example\b',audit,re.M))==1
want='RectangularH3.Gale.Actual6110.'+names[0]
s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s and 'Exit status: 0' in s
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S);assert len(rows)==1 and rows[0][0]==want
ax=[x.strip() for x in rows[0][1].split(',') if x.strip()];assert set(ax)<={'propext','Classical.choice','Quot.sound'}
assert 'replaying '+m in Path(m+'-INDEPENDENT-K.log').read_text()
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':1,'axioms':{want:ax},'official_effect':'none; actual full-free positive-private physical payment consumer only, final shared full-r endpoint awaits'} ,indent=2)+'\n')
EXACT_STAGE9_AUDIT
return_new_stage9 H3-Actual-Free-Positive-Private-Stage9-True-Same-Raw-Physical-Payments-For-Shared-Original-All-R-Consumer-Dec29 "$Stage9"

if [[ "$stage8_status" != 0 ]];then echo "INDEPENDENT_STAGE9_COMPLETED_STAGE8_STILL_UNACCEPTED $stage8_status";exit "$stage8_status";fi
echo "BOTH_STAGE8_AND_STAGE9_ACTUAL_ACCEPTED"
