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
# Receipt-only selected-name list for the optional subsequent exact Grid donor comparison.
prev=(cap/'all-previous-actual-original-selected-names.txt').read_text().splitlines()+[x.split('\t',1)[1] for x in old[physStem+'.olean.selected.tsv'].decode().splitlines()]
(cap/'all-previous-actual-original-selected-names.txt').write_text('\n'.join(sorted(set(prev)))+'\n')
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
# New proof source, exactly one observed v91 coordinate alias rewrite.
# Original Stage10 statement, all data and hypotheses, Stage11 source
# and both exact audits unchanged from original R6 source pin.
source_rows=json.loads("[{\"name\":\"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.lean\",\"sha\":\"cfcb17fa96897c036d01365f6c1684102ba4b2d37979439845249cae04aa9ab4\",\"bytes\":9414,\"content\":\"import TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28\\n\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n\\n/-- Actual full-width free and anchored chart at its own true regular raw\\nL. The original nodal all-r kernel and every selected owner are sent by\\nONE common physical read to exactly their real full-f graph and cut.\\nReverse onto-ness is the existing accepted dimension theorem on the\\noriginal marks, not an independently manufactured form. -/\\ntheorem nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\n    {B u f E d r m:ℕ}(dim:B=d+u)(b2:2≤B+1)\\n    (he:E=2*(B+1)+f)(size:r+E=(3+(u+f))*(B+1))\\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (v:Fin (B+1)→ℂ)(hv:Function.Injective v)\\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\\n    (geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (_root_.LinearMap.ker (u2OriginalSumCovector1254 ℂ B)))\\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\\n       u2OriginalSumCovector1254 ℂ B Y=1)\\n    (good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw):\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\\n       _root_.Module.finrank ℂ ↥(nativeFreeOriginalLiteralFullDec28 x y)=E ∧\\n       ∃iso:↥(nativeFreeOriginalLiteralFullDec28 x y)≃ₗ[ℂ](Fin E→ℂ),\\n         ∀i,((nativeFreeOriginalLiteralBothDec28 x y (pos i)).comap (nativeFreeOriginalLiteralFullDec28 x y).subtype).map iso.toLinearMap=\\n            nativeFreeActualCutPolarDec28 ord v raw (lab i):=by\\n  classical\\n  choose θ bas Y eig anc norm using geo\\n  let rel:Fin u⊕Fin f≃Fin (u+f):=finSumFinEquiv\\n  let sel:Fin u↪Fin (u+f):=⟨fun l=>rel (.inl l),fun _ _ h=>Sum.inl.inj (rel.injective h)⟩\\n  let free(l:Fin f):=rel (.inr l)\\n  have cover(t:Fin (u+f)):(∃i,sel i=t)∨(∃l,free l=t):=by\\n    cases eq:rel.symm t with\\n    | inl i=>exact .inl ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\\n    | inr i=>exact .inr ⟨i,(congrArg rel eq).symm.trans (rel.apply_symm_apply t)⟩\\n  let S:=M2PartialLabels6592135 (B+1) (u+f) u\\n  let axis:M2TrueAxis6592135 (u+f)≃Fin (3+(u+f)):=finSumFinEquiv\\n  let idx:S≃Fin r:=Fintype.equivOfCardEq ((nativeFreeAllOriginalPhysicalLabelsHaveExactlyTheCriticalRankManyMarksDec28 (B:=B) (u:=u) (f:=f) he size).trans (Fintype.card_fin r).symm)\\n  let pos:(Fin (m+1)⊕Fin m)↪Fin r:=⟨fun i=>idx (.inl (lab i)),fun _ _ h=>lab.injective (Sum.inl.inj (idx.injective h))⟩\\n  let L(t:Fin (u+f)):=u2EntireOriginalL1342 raw (rel.symm t)\\n  let scale(t:Fin (u+f)):=θ (rel.symm t)\\n  let basis(t:Fin (u+f)):=bas (rel.symm t)\\n  let g:Fin (B+1)→ℂ:=Pi.single 0 1\\n  let β:=u2OriginalSumCovector1254 ℂ B\\n  have βi(i:Fin (B+1)):β (Pi.single i 1)=1:=by\\n    change (∑j,(Pi.single i 1:Fin (B+1)→ℂ) j)=1\\n    simp [Pi.single_apply]\\n  have srel(l:Fin u):rel.symm (sel l)=Sum.inl l:=rel.symm_apply_apply (.inl l)\\n  let YY(l:Fin u):=Y (.inl l)\\n  have eigA(t:Fin (u+f))(l:Fin B):L t ((basis t l).val)=scale t l • ((basis t l).val):=eig _ _\\n  have ancA(l:Fin u):YY l-L (sel l) (YY l)=g:=by simpa only [YY,L,srel,g] using anc (.inl l)\\n  let px:=RectangularH3.Gale.m2PartialXLarge6592135 sel (fun j=>v j^2) v scale\\n  let py:=RectangularH3.Gale.m2PartialYLarge6592135 (b:=B+1) (f:=u+f) (u:=u) (fun t l=>(basis t l).val) YY\\n  let x(t:Fin r)(j:Fin (3+(u+f))):=px (idx.symm t) (axis.symm j)\\n  let y(t:Fin r):=py (idx.symm t)\\n  let take:(Fin (B+1)→Fin (3+(u+f))→ℂ)→ₗ[ℂ](Fin (B+1)→M2TrueAxis6592135 (u+f)→ℂ):=\\n    {toFun:=fun F j t=>F j (axis t),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}\\n  let read:=RectangularH3.Gale.m2LargeCommonRead6592135 free L g\\n  let num:=nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord\\n  let real:=num.comp (read.comp take)\\n  let K(i:Fin (m+1)⊕Fin m):=nativeFreeActualCutPolarDec28 ord v raw (lab i)\\n  obtain ⟨dims,top,_,_,_⟩:=nativeFreeGoodRawRecoversEveryGenuineCutAndSenderReceiverFourteenDec28 dim ord v lab raw good\\n  have spans:(⨆i,K i)=⊤:=by\\n    apply top_unique\\n    change Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))=⊤ at top\\n    rw [←top]\\n    apply Finset.sup_le\\n    intro i _\\n    exact le_iSup K (.inl i)\\n  have toAnn(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈nativeFreeOriginalLiteralBothDec28 x y (pos i)):RectangularH3.Nodal.Ann px py (.inl (lab i)) (take F):=by\\n    obtain ⟨radial,lft,rgt⟩:=(nativeFreeOriginalLiteralBothExactlyItsThreeActualRawMarkEquationsDec28 x y (pos i) F).mp mem\\n    have reindex(t:S)(j:Fin (B+1)):\\n        (∑l:Fin (3+(u+f)),x (idx t) l*F j l)=(∑a,px t a*(take F) j a):=by\\n      rw [←axis.sum_comp (fun l:Fin (3+(u+f))=>x (idx t) l*F j l)]\\n      simp only [x,Equiv.symm_apply_apply,take,LinearMap.coe_mk,AddHom.coe_mk]\\n    refine ⟨?_,?_,?_⟩\\n    · intro q\\n      have hh:=congrFun radial (idx q)\\n      simpa only [nativeFreeOriginalLiteralAllMarksApplyDec28,y,Equiv.symm_apply_apply,Pi.zero_apply,reindex] using hh\\n    · intro a\\n      have hh:=congrFun rgt (axis a)\\n      simp only [LinearMap.pi_apply,nativeFreeOriginalLiteralRightAtApplyDec28,Pi.zero_apply] at hh\\n      let t:S:=Sum.inl (lab i)\\n      change (∑j,py (idx.symm (idx t)) j*F j (axis a))=0 at hh\\n      have ht:idx.symm (idx t)=t:=idx.symm_apply_apply t\\n      have hs:((∑j,py (idx.symm (idx t)) j*F j (axis a)):ℂ)=∑j,py t j*F j (axis a):=\\n        congrArg (fun z:S=>∑j,py z j*F j (axis a)) ht\\n      change (∑j,py t j*F j (axis a))=0\\n      exact hs.symm.trans hh\\n    · intro j\\n      have hh:=congrFun lft j\\n      simp only [LinearMap.pi_apply,nativeFreeOriginalLiteralLeftAtApplyDec28,Pi.zero_apply] at hh\\n      change (∑l,x (idx (.inl (lab i))) l*F j l)=0 at hh\\n      exact (reindex _ j).symm.trans hh\\n  have pair(i)(F:(Fin (B+1)→Fin (3+(u+f))→ℂ))(mem:F∈nativeFreeOriginalLiteralBothDec28 x y (pos i)):real F∈K i ∧ (real F=0→F=0):=by\\n    let H:=take F\\n    let phys:=read H\\n    have rd:=RectangularH3.Gale.m2_large_ann_joint_recovery6592135 sel free cover v (fun j=>v j^2) hv scale β basis L g\\n        (βi 0) βi eigA YY ancA (fun l=>norm (.inl l)) (lab i) H (toAnn i F mem)\\n    let R:trueRow1606 (K:=ℂ) (lab i):=⟨phys.1.1,LinearMap.mem_ker.mpr rd.1⟩\\n    have sl(j:Fin (B+1)):phys.1.2 j= -(v (lab i)+v j)*R.val j:=by\\n      change phys.1.2 j= -(v (lab i)+v j)*phys.1.1 j\\n      rw [rd.2.1 j]\\n      by_cases h:lab i=j\\n      · subst j;rw [rd.1,mul_zero,mul_zero]\\n      · have ne:v (lab i)-v j≠0:=sub_ne_zero.mpr (fun eq=>h (hv eq))\\n        field_simp [ne]\\n        ring\\n    have usedA(l:Fin u)(j:Fin (B+1)):L (sel l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inl l) (lab i) j):=by\\n      simpa only [L,srel] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inl l) (lab i) j\\n    have usedF(l:Fin f)(j:Fin (B+1)):L (free l) (Pi.single (lab i) 1) j=eval raw (u2RawCutVector1314 (.inr l) (lab i) j):=by\\n      simpa only [L,free,Equiv.symm_apply_apply] using u2_actual_L_columns_are_the_evaluated_polynomials1342 raw (.inr l) (lab i) j\\n    have freeRead(l:Fin f):phys.2 l=∑j,eval raw (u2RawCutVector1314 (.inr l) (lab i) j)*R.val j:=by\\n      have hh:=rd.2.2.1 l\\n      change phys.2 l=∑j,L (free l) (Pi.single (lab i) 1) j*R.val j at hh\\n      simpa only [usedF] using hh\\n    have anchor:R∈(nativeFreeActualAnchorRowsDec28 raw (lab i)).ker:=by\\n      apply LinearMap.mem_ker.mpr;funext l\\n      have hh:=rd.2.2.2.1 l\\n      change (∑j,(g j+L (sel l) (Pi.single (lab i) 1) j)*R.val j)=0 at hh\\n      change (∑j,(g j+eval raw (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j)=0\\n      simpa only [usedA] using hh\\n    let A:=nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) (lab i)\\n    have eqReal:real F=A R:=by\\n      funext j\\n      obtain ⟨q,rfl⟩:=ord.symm.surjective j\\n      have coords:=nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (lab i) R\\n      have atq:=nativeFreeOriginalPhysicalProductReadAtInverseCoordinateDec28 ord phys q\\n      rcases q with k|k|l\\n      · exact atq.trans (coords.1 k).symm\\n      · exact atq.trans ((sl k).trans (coords.2.1 k).symm)\\n      · exact atq.trans ((freeRead l).trans (coords.2.2 l).symm)\\n    constructor\\n    · rw [eqReal]\\n      exact ⟨R,anchor,rfl⟩\\n    · intro zr\\n      have zeroPhys:nativeFreeOriginalPhysicalProductToExactOrderedGraphDec28 ord phys=0:=zr\\n      have zeroH:=rd.2.2.2.2 (nativeFreeOriginalPhysicalProductReadNoLossDec28 ord phys zeroPhys)\\n      funext j a\\n      obtain ⟨k,rfl⟩:=axis.surjective a\\n      exact congrFun (congrFun zeroH j) k\\n  obtain ⟨amount,e,_,all⟩:=\\n    RectangularH3.Gale.u2_the_same_forward_read_on_the_actual_source_polar_of_each_selected_mark_recovers_the_whole_unaugmented_nodal_kernel_and_the_exact_individual_postcut_planes_without_a_reverse_constructor_dec27\\n      (show 2≤3+(u+f) by omega) b2 size (show E=d+(3+(u+f)+(B+1)-2) by omega)\\n      (show _root_.Module.finrank ℂ (Fin E→ℂ)=E by simp) x y pos real K dims spans\\n      (fun i F h=>(pair i F h).1) (fun i F h=>(pair i F h).2)\\n  exact ⟨x,y,pos,amount,e,all⟩\\n\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.audit.lean\",\"sha\":\"193835a82229b9088efa72ad21b35dfd726997a1d271f480ecde9ff6b376001c\",\"bytes\":2075,\"content\":\"import OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28 : ∀ {B u f E d r m:ℕ}(_dim:B=d+u)(_b2:2≤B+1)\\n    (_he:E=2*(B+1)+f)(_size:r+E=(3+(u+f))*(B+1))\\n    (ord:Fin E≃Real6110Outputs1606 (B+1) f)\\n    (v:Fin (B+1)→ℂ)(_hv:Function.Injective v)\\n    (raw:U2CutRaw1314 B u f→ℂ)(lab:(Fin (m+1)⊕Fin m)↪Fin (B+1))\\n    (_geo:∀l:Fin u⊕Fin f,∃(θ:Fin B→ℂ)(bas:_root_.Module.Basis (Fin B) ℂ (_root_.LinearMap.ker (u2OriginalSumCovector1254 ℂ B)))\\n       (Y:Fin (B+1)→ℂ),(∀i,u2EntireOriginalL1342 raw l (bas i).val=θ i • (bas i).val) ∧\\n       Y-u2EntireOriginalL1342 raw l Y=Pi.single (0:Fin (B+1)) 1 ∧\\n       u2OriginalSumCovector1254 ℂ B Y=1)\\n    (_good:nativeFreePZeroPhysicalRankGoodDec28 (E:=E) v lab raw),\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n       (pos:(Fin (m+1)⊕Fin m)↪Fin r),\\n       _root_.Module.finrank ℂ ↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))=E ∧\\n       ∃iso:↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))≃ₗ[ℂ](Fin E→ℂ),\\n         ∀i,(((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i))).comap ((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)).subtype).map iso.toLinearMap=\\n            nativeFreeActualCutPolarDec28 ord v raw (lab i))\\n#print axioms nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.lean\",\"sha\":\"5f3c5cbb9dc0fc060f3f8354e18aa9a6852ca9a4bc67456b0b2bbfdc7a78dcac\",\"bytes\":3431,\"content\":\"import OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2\\n\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n\\n/-- Actual one-roster local donor for the final original p=0 root consumer,\\nin the full-width free-row branch, with all physical variables chosen once.\\nIt needs ONLY the true numeric paper constraints, not a rank oracle or\\nan independent eigen/mark/owner supplier. The common root consumer then\\nhandles full-r relabelling and the true ordinary/mixed row split. -/\\ntheorem actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\\n    {B f u d E r m s:ℕ}(he:E=2*(B+1)+f)(dim:B=d+u)\\n    (size:r+E=(3+(u+f))*(B+1))\\n    (b2:2≤B+1)(dp:2≤d)(up:2≤u)(mass:E=m*d+s)\\n    (sd:s≤d)(fill:s≤m)(fit:d-s≤m-s+1)(room:2*m+1≤B+1):\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n        (pos:(Fin (m+1)⊕Fin m)↪Fin r)(iso:↥(nativeFreeOriginalLiteralFullDec28 x y)≃ₗ[ℂ](Fin E→ℂ))\\n        (K:(Fin (m+1)⊕Fin m)→Submodule ℂ (Fin E→ℂ)),\\n      (∀i,((nativeFreeOriginalLiteralBothDec28 x y (pos i)).comap (nativeFreeOriginalLiteralFullDec28 x y).subtype).map iso.toLinearMap=K i) ∧\\n      (∀i,_root_.Module.finrank ℂ (K i)=d) ∧\\n      (⨆i:Fin (m+1),K (.inl i))=⊤ ∧\\n      _root_.Module.finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d ∧\\n      (∀g:Fin m→Fin E→ℂ,(∀i,g i∈K (.inr i))→(∑i,g i)=0→∀i,g i=0) ∧\\n      (∀g:Fin (m+1)→Fin E→ℂ,(∀i,g i∈K (.inl i))→(∑i,g i)=0→g≠0→\\n          span ℂ (Set.range g)⊔(⨆i:Fin m,K (.inr i))=⊤):=by\\n  classical\\n  have physicalCard:Fintype.card (Fin E)=Fintype.card (Real6110Outputs1606 (B+1) f):=by\\n    change Fintype.card (Fin E)=Fintype.card (Fin (B+1)⊕(Fin (B+1)⊕Fin f))\\n    simp only [Fintype.card_fin,Fintype.card_sum]\\n    omega\\n  let ord:Fin E≃Real6110Outputs1606 (B+1) f:=Fintype.equivOfCardEq physicalCard\\n  let lab:(Fin (m+1)⊕Fin m)↪Fin (B+1):=finSumFinEquiv.toEmbedding.trans\\n    (Fin.castLEEmb (show (m+1)+m≤B+1 by omega))\\n  obtain ⟨v,hv,_,every⟩:=\\n    actual_full_width_free_pzero_has_one_regular_original_raw_table_before_each_roster_with_all_physical_rank_tests_and_the_entire_native_eigen_roster_dec28\\n       he dim ord dp up mass sd fill fit\\n  obtain ⟨raw,good,geo⟩:=every lab\\n  obtain ⟨x,y,pos,_,iso,same⟩:=\\n    nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\\n       dim b2 he size ord v hv raw lab geo good\\n  let K(i:Fin (m+1)⊕Fin m):=nativeFreeActualCutPolarDec28 ord v raw (lab i)\\n  obtain ⟨dims,full,md,direct,all⟩:=nativeFreeGoodRawRecoversEveryGenuineCutAndSenderReceiverFourteenDec28 dim ord v lab raw good\\n  have sEq:Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))=⨆i:Fin (m+1),K (.inl i):=Finset.sup_univ_eq_iSup _\\n  have rEq:Finset.univ.sup (fun i:Fin m=>K (.inr i))=⨆i:Fin m,K (.inr i):=Finset.sup_univ_eq_iSup _\\n  refine ⟨x,y,pos,iso,K,same,dims,?_,?_,direct,?_⟩\\n  · exact sEq.symm.trans full\\n  · rwa [←rEq]\\n  · intro g mem zero nz\\n    rw [←rEq]\\n    exact all g mem zero nz\\n\\nend\\nend RectangularH3.Gale.Actual6110\\n\"},{\"name\":\"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.audit.lean\",\"sha\":\"f7ea62d96ceba7bf4d73165127b94738b19ec5307567f763fbfb984ea687fee7\",\"bytes\":2019,\"content\":\"import ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2\\nnamespace RectangularH3.Gale.Actual6110\\nopen Matrix MvPolynomial Module LinearMap Submodule\\nopen scoped BigOperators Classical\\nset_option autoImplicit false\\nnoncomputable section\\n#check (@actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28 : ∀ {B f u d E r m s:ℕ}(_he:E=2*(B+1)+f)(_dim:B=d+u)\\n    (_size:r+E=(3+(u+f))*(B+1))\\n    (_b2:2≤B+1)(_dp:2≤d)(_up:2≤u)(_mass:E=m*d+s)\\n    (_sd:s≤d)(_fill:s≤m)(_fit:d-s≤m-s+1)(_room:2*m+1≤B+1),\\n    ∃(x:Fin r→Fin (3+(u+f))→ℂ)(y:Fin r→Fin (B+1)→ℂ)\\n        (pos:(Fin (m+1)⊕Fin m)↪Fin r)(iso:↥((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y))≃ₗ[ℂ](Fin E→ℂ))\\n        (K:(Fin (m+1)⊕Fin m)→Submodule ℂ (Fin E→ℂ)),\\n      (∀i,(((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.both x y (pos i))).comap ((show Submodule ℂ (Fin (B+1)→Fin (3+(u+f))→ℂ) from RectangularH3.Gale.RawArbitraryFieldDimensionDec26.full x y)).subtype).map iso.toLinearMap=K i) ∧\\n      (∀i,_root_.Module.finrank ℂ (K i)=d) ∧\\n      (⨆i:Fin (m+1),K (.inl i))=⊤ ∧\\n      _root_.Module.finrank ℂ ↥(⨆i:Fin m,K (.inr i) : Submodule ℂ (Fin E→ℂ))=m*d ∧\\n      (∀g:Fin m→Fin E→ℂ,(∀i,g i∈K (.inr i))→(∑i,g i)=0→∀i,g i=0) ∧\\n      (∀g:Fin (m+1)→Fin E→ℂ,(∀i,g i∈K (.inl i))→(∑i,g i)=0→g≠0→\\n          span ℂ (Set.range g)⊔(⨆i:Fin m,K (.inr i))=⊤))\\n#print axioms actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\\nend\\nend RectangularH3.Gale.Actual6110\\n\"}]")
for a in source_rows:
 b=a['content'].encode();assert len(b)==a['bytes'] and H(b)==a['sha'],a['name']
 (w/'results'/a['name']).write_bytes(b)
(w/'results'/"OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2.types-axioms-names.json").write_text("[\"nativeFreeRegularActualPhysicalRosterGivesExactOriginalFullNodalKernelAndSelectedPolarsDec28\"]\n")
(w/'results'/"ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2.types-axioms-names.json").write_text("[\"actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\"]\n")
(w/'results'/'STAGE10-R7-V91-EXACT-ORIGINAL-LABEL-ALIAS-REWRITE-ONLY.json').write_text(json.dumps({'previous_actual_job':161774650985,'previous_actual_log_sha256':'7efc4d93f922385b727d8b694f67b0e7903e304cc6eede05099f35ad4c38b706','previous_actual_log_bytes':25732,'previous_immutable_R6_source':{"commit":"05df0bb0d5157b817b1d403b6863273826a51989","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/capsule-stage10-R6-actual-v89-carriers-101-102-only-new10-11-with-exact-byte-receipt-audit.sh","bytes":94881,"sha256":"c7012a407dcf56ba9bf4eebcdabd9f6e6eb1ba73e6fd8fdbe49472d3e645edc7","exact_readback":True},'observed_actual_error':'line88 rw Equiv.symm_apply_apply at hh could not find implicit-transparency instance of original S alias; target hh sum py(idx.symm(idx(Sum.inl lab))) j * F j(axis a)=0; desired equal sum py(Sum.inl lab) j * F j(axis a)=0. New proof defines t:S and ht:idx.symm(idx t)=t; congrArg gives former sum = latter sum; hs.symm.trans hh has exact desired orientation. No changed theorem type or physical inputs.','previous_stage10_source_sha256':'6675d43ab89c38dde0b5b33a2d9874a9347d90977cf6a922680330dfb1f331e8','new_stage10_source_sha256':'cfcb17fa96897c036d01365f6c1684102ba4b2d37979439845249cae04aa9ab4','unchanged_audits_and_11':[{k:a[k]for k in ('name','sha','bytes')}for a in source_rows[1:]],'old_actual_carriers':old_carriers,'no_old_selected_donor_fetch':True,'new_checks':[10,11]},ensure_ascii=False,indent=2)+'\n')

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
m101=ActualOriginalTypedNodalBankCarrierAndExactFullFreeProductReadOnSelectedPhysicalRootsDec28
m102=TheLiteralPiCarriersOfTheOriginalRawNodalFullPolarAndEveryActualMarkedEquationAreExactlyTheExistingSelectedPhysicalConstantsDec28
m9=AtEveryActualRegularFreeRawWithTheOriginalNativeRankTestsTheExactPostcutPolarsRecoverTheWholeSenderSpanReceiverDirectnessAndEveryFourteenDec28R2
m10=OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2
m11=ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2
phys=SelectedActualFreeNativeAllRPhysicalOwnerAndForwardReadRootsOnCheckedOriginalRegularRawDec28
m8=OneActualFullWidthFreePZeroNativeRawTableHasTheWholeRegularSpectrumAndAllOriginalOwnerAndAugmentedRankBillsOnTheSamePhysicalPrelandDec28
selspec=SelectedActualFreeNativeRegularOriginalSpectralRootsOnCheckedPrelandDec28
return_actual() {
 local m="$1" stage="$2" status="$3" d="$W/returned-free-stage-$2-$3" outname artifact
 mkdir "$d"
 cp "$m.olean" "$m.lean" "$m.audit.lean" "$m.types-axioms-names.json" "$m-STRICT.log" CAPSULE-PIN.txt STAGE10-R7-V91-EXACT-ORIGINAL-LABEL-ALIAS-REWRITE-ONLY.json exact-donor-and-standard-index.json standard-facets.log REUSED-ACTUAL-STAGE{1,2,3,4,5,6,7,8,9,101,102}-RECEIPT.json REUSED-ACTUAL-SPECTRAL-SELECTED-RECEIPT.json REUSED-ACTUAL-PHYSICAL-53-SELECTED-RECEIPT.json REUSED-EXACT-SELECTED-OLD-ROOTS.json "$d/"
 for x in "$m-TYPE-AXIOMS.log" "$m-INDEPENDENT-K.log" "$m-EXACT-TYPES-AXIOMS.json";do if [[ -f "$x" ]];then cp "$x" "$d/";fi;done
 sha256sum "$m8.olean" "$selspec.olean" "$m9.olean" "$phys.olean" "$m101.olean" "$m102.olean" > "$d/EXACT-PHYSICAL-PARENTS.txt"
 if (( stage==11 ));then sha256sum "$m10.olean" >> "$d/EXACT-PHYSICAL-PARENTS.txt";fi
 if [[ "$status" == ACCEPTED ]];then
  outname="H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-$stage-Exact-Types-And-Independent-K-R7-Dec28.tar.xz"
 else
  printf '%s\n' "UNACCEPTED exact candidate: $status. Original source and raw preserved; not counted." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
  outname="H3-UNACCEPTED-CANDIDATE-Free-Native-Original-Whole-R-Physical-Stage-$stage-Pending-$status-R7-Dec28.tar.xz"
 fi
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r x;do sha256sum "$x";done > "$W/actual-stage-sums-$stage";cp "$W/actual-stage-sums-$stage" SHA256SUMS
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
for stage in 10 11;do
 if (( stage==10 ));then m="$m10";else m="$m11";fi
 if ! /usr/bin/time -v timeout 330 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m-STRICT.log" 2>&1;then tail -160 "$m-STRICT.log";exit 75;fi
 if ! /usr/bin/time -v timeout 360 "$fixed_bin/leanchecker" -v "$m" > "$m-INDEPENDENT-K.log" 2>&1;then tail -140 "$m-INDEPENDENT-K.log";return_actual "$m" "$stage" K;exit 77;fi
 grep -F "replaying $m" "$m-INDEPENDENT-K.log"
 if ! /usr/bin/time -v timeout 300 "$fixed_bin/lean" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false "$m.audit.lean" > "$m-TYPE-AXIOMS.log" 2>&1;then tail -140 "$m-TYPE-AXIOMS.log";return_actual "$m" "$stage" TYPE-AXIOMS;exit 76;fi
 if ! python3 - "$m" <<'AUDIT'
import re,json,sys
from pathlib import Path
m=sys.argv[1];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
names=json.loads(Path(m+'.types-axioms-names.json').read_text());assert len(names)==1
audit=Path(m+'.audit.lean').read_text()
assert re.findall(r'^#check \(@(\w+)\s*:',audit,re.M)==names and re.findall(r'^#print axioms (\w+)',audit,re.M)==names
want={'RectangularH3.Gale.Actual6110.'+n for n in names};found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 x=[z.strip() for z in a.split(',') if z.strip()];assert n not in found and set(x)<={'propext','Classical.choice','Quot.sound'};found[n]=x
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want,(found,want)
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':1,'axioms':found,'official_effect':'none; final actual free p0 Grid consumer separate'},indent=2)+'\n')
AUDIT
 then return_actual "$m" "$stage" TYPE-AXIOMS-RECEIPT;exit 76;fi
 return_actual "$m" "$stage" ACCEPTED
done

# Optional direct final proof on the SAME already verified physical runner.
# It starts ONLY after Stage10 and 11 have each been emitted, so any
# transport/setup/final proof failure cannot lose accepted 10/11.
python3 - "$W" <<'FINALFETCH'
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
prefix=ROOT.removesuffix('CI-REMOTE/')
# Both new physical stages were already emitted as exact K-passed returns.
# Do not claim a Git pin for their new archives before root publication;
# record exact returned aggregate bytes/hash and each raw receipt instead.
stage_rows=[]
for stage,stem in [(10,'OneRegularFullWidthFreeNativeOwnerChartAtItsExactCriticalRankGivesTheOriginalAllMarkNodalAmbientAndEverySelectedPhysicalPolarByTheSameGlobalReadDec28R2'),(11,'ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2')]:
 raw=(w/'results'/(stem+'.olean')).read_bytes()
 rec=json.loads((w/'results'/(stem+'-EXACT-TYPES-AXIOMS.json')).read_text())
 assert rec['exact_type_examples']==1 and len(rec['axioms'])==1 and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
 assert all('Exit status: 0' in (w/'results'/(stem+'-'+k+'.log')).read_text() for k in ['STRICT','TYPE-AXIOMS','INDEPENDENT-K'])
 name=f'H3-Actual-Free-Native-Original-Whole-R-Physical-Stage-{stage}-Exact-Types-And-Independent-K-R7-Dec28.tar.xz'
 b=(w/name).read_bytes();fs=unpack(b);assert fs[stem+'.olean']==raw
 stage_rows.append({'stage':stage,'raw_sha256':H(raw),'actual_return_archive':name,'archive_sha256':H(b),'archive_bytes':len(b),'exact_type_axioms':rec,'actually_independent_K_checked':True})
(w/'results'/'FINAL-EXACT-PHYSICAL-PARENTS-IMMUTABLE-RESTORE.json').write_text(json.dumps({'actual_same_runner_new_10_11_early_returned':stage_rows,'past_exact_parent_receipts':{n.name:json.loads(n.read_text()) for n in (w/'results').glob('REUSED-ACTUAL-*-RECEIPT.json')},'no_repeat_prior_Lean':True},indent=2)+'\n')

pinned=json.loads((cap/'STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json').read_text())
donor=cap/'spectral-donor';donor.mkdir()
a=pinned['R19_actual_shared_principal']
b=base64.b64decode(b''.join(get(a['git'],prefix+a['path']).split()),validate=True)
assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256'];fs=unpack(b);assert len(fs)-1==a['archive_members_sha']
raw=fs[a['member']];assert H(raw)==a['raw_sha']
(donor/pathlib.PurePosixPath(a['member']).name).write_bytes(raw)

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

# Extra original common Grid theorem parents: only exact publicly pinned
# old bodies are read, final required proofs selected in the actual
# one-table original environment instead of a duplicate full import.
def safe_old_archive(b):
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  fs={}
  for m in t:
   n=m.name.removeprefix('./');q=pathlib.PurePosixPath(n)
   assert not q.is_absolute() and '..' not in q.parts
   if m.isdir():continue
   assert m.isfile() and n not in fs
   fs[n]=t.extractfile(m).read()
  sums={n.removeprefix('./'):h for h,n in (l.split('  ',1) for l in fs['SHA256SUMS'].decode().splitlines())}
  assert set(sums)==set(fs)-{'SHA256SUMS'}
  for n,h in sums.items():assert H(fs[n])==h,n
  return fs
shared_old=json.loads("[{\"commit\":\"a52e35939b6357d97e73aabd59676dd7b1e5650c\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Dec27-U2-Original-Postmark-Actual-Shared-Pencil-And-696-Work-Round2/checked/H3-U2-Independent-K-Verified-Genuine-Postmark-Dual-Field-Restriction-And-The-Single-True-Coefficient-Pencil-after-Certified-4975-Dec27.tar.xz\",\"archive_sha256\":\"0fec4b5fcc41ef7873f3095ec7f0156c5e2a41e3d58158ce6a503f859abc10a5\",\"archive_bytes\":244104,\"library\":\"libfile_fde3_f-5b5268a941b88191a0f58bb477fa5a45_d793ecd50af08191a0a41d7e23b43661\",\"objects\":[[\"U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3\",\"delta/U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3.olean\",\"457155c4c1f418be059f0221ffe9283c103f2d52b4a6331a47ea49b146cb351e\",883512]],\"verified_members\":25,\"encoding\":\"raw\"},{\"commit\":\"0b88595ea9b0fe2f3f2f57ee3a1d92abf0de94f3\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Original-661-True-Physical-t-general-pencil-R3-Differential-Dec26.tar.xz\",\"archive_sha256\":\"fe2dd1c14af4dbed616a2c9985a74740416b958a2405b0225f119cb01d0aedba\",\"archive_bytes\":146208,\"library\":\"libfile_fde3_f-1c131b875dc081919c42b8e2c492dd18_d793ecd50af08191a0a41d7e23b43661\",\"objects\":[[\"U2TheActualFinalSharedCoefficientPencilFindsAnInjectiveGaleCorrectionOnEveryRemainingSenderDimensionWithoutAParameterCountDec26R2\",\"delta/U2TheActualFinalSharedCoefficientPencilFindsAnInjectiveGaleCorrectionOnEveryRemainingSenderDimensionWithoutAParameterCountDec26R2.olean\",\"ba77311777a9ff80f8b8300099c7ff46247c2dfd77150fd854604f326498f006\",510704]],\"verified_members\":16,\"encoding\":\"raw\"},{\"commit\":\"a91ecb463d50a27c24a088fa2d7f5ce65df86c41\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Dec27-U2-Original-696-Physical-warm-81a4c1a93c71/H3-U2-Independent-K-Verified-Real-696-Original-Native-Physical-Unit-dbc88ee6cd0168f2-Dec27.tar.xz\",\"archive_sha256\":\"81a4c1a93c716ccc6349deb3165edd68381738fa681c18166e3abb6bfc92ad35\",\"archive_bytes\":33416,\"library\":\"libfile_fde3_f-57bc3114f32c8191a0550822e833dd32_d793ecd50af08191a0a41d7e23b43661\",\"objects\":[[\"U2TheActualOriginalNoPrivateMixedGridUsesOnlyItsLiteralDirectReceiverGroupsTheTrueSenderBudgetAndEveryFourteenAtOneOriginalListOfRankManyMarksDec27ReusesExactRawArbitraryFieldNodalSpacesR2EntireGroupOnceR3\",\"delta/U2TheActualOriginalNoPrivateMixedGridUsesOnlyItsLiteralDirectReceiverGroupsTheTrueSenderBudgetAndEveryFourteenAtOneOriginalListOfRankManyMarksDec27ReusesExactRawArbitraryFieldNodalSpacesR2EntireGroupOnceR3.olean\",\"dbc88ee6cd0168f232c0ef896b26eea1d2c489c50fb324970338d3c3230d92cc\",98776]],\"verified_members\":14,\"encoding\":\"raw\"},{\"commit\":\"b37b0947f5687bd49021db5dd241bc20f8dfd688\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Dec27-U2-Actual-Prescribed-Rank-Marks-And-All-Receivers-6118/H3-U2-Independent-K-Verified-Genuine-Physical-Common-Original-Mark-List-and-Genuine-All-Receiver-Coefficient-Pencil-to-Original-Grid-after-Certified-4975-Dec27.tar.xz\",\"archive_sha256\":\"ed45d8447f795449f94b8f4eac0491d589f639d3f6543dfef9ec07af69c918d3\",\"archive_bytes\":102532,\"library\":\"libfile_fde3_f-8432995650f4819185c60483d500adc5_d793ecd50af08191a0a41d7e23b43661\",\"objects\":[[\"U2TheTrueSharedRowPencilOnOneBeforeMarkedOriginalRankListReturnsTheActualCompleteGaleRelationAndGridWithoutAnyIndependentFullGammaRowRankSupplierDec27EntireGroupOnceR2\",\"delta/U2TheTrueSharedRowPencilOnOneBeforeMarkedOriginalRankListReturnsTheActualCompleteGaleRelationAndGridWithoutAnyIndependentFullGammaRowRankSupplierDec27EntireGroupOnceR2.olean\",\"cccac3f2aa4bbb8602f1b6549be554e092c4bf74a6548c20f138a490ff59fb0d\",371032]],\"verified_members\":16,\"encoding\":\"raw\"},{\"commit\":\"59cb74bfeeb84f40b0f21fa0c2b505fde16f547f\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Dec28-U3-Recovery/H3-Arbitrary-Positive-Owner-Group-One-Original-Physical-Direct-Sum-Pays-All-True-Unrounded-Rows-And-Grid-Ordinary-Eight-Audits-Three-Independent-K-Dec28.tar.xz.part000\",\"archive_sha256\":\"8c8c184ad4f847bc5ace9341de3a90e2790d4af8c1daf2644da32453c609c88c\",\"archive_bytes\":323688,\"library\":\"libfile_fde3_f-96b1b98a25e881918add25768acfac8f_d793ecd50af08191a0a41d7e23b43661\",\"objects\":[[\"ArbitraryNumberOfTrueOriginalOwnerPolarSummandsOneBeforemarkedWitnessGivesOneSimultaneousOpenForAllLabelledTuplesDec28\",\"ArbitraryNumberOfTrueOriginalOwnerPolarSummandsOneBeforemarkedWitnessGivesOneSimultaneousOpenForAllLabelledTuplesDec28.olean\",\"f718f7bef1d744f07cc91ed9c30f90881cfbe58fbc2584bae5eaa8a1afae1076\",368512],[\"EveryArbitraryCardinalityDirectGroupAtTheSameActualMarksPaysAllNativeOrdinaryPZeroRowsIncludingEveryRealRemainderDec28\",\"EveryArbitraryCardinalityDirectGroupAtTheSameActualMarksPaysAllNativeOrdinaryPZeroRowsIncludingEveryRealRemainderDec28.olean\",\"b21f143c91fa799d706875b93885e50e3156a7db2f91fffac8a54aaab95ac3c8\",355600],[\"OneGenuineOriginalDirectOwnerTupleAtAnyWidthClosesEveryOrdinaryUnroundedRowAtOneGenericSetOfMarksAndRealGridDec28\",\"OneGenuineOriginalDirectOwnerTupleAtAnyWidthClosesEveryOrdinaryUnroundedRowAtOneGenericSetOfMarksAndRealGridDec28.olean\",\"02b80cdbd290f561a2a111df90a16c5e6c3e06741d940887bf03fd8df1ba4b67\",97056]],\"verified_members\":40,\"encoding\":\"raw\"},{\"commit\":\"bc91da6422da12e99f26db0d637f86b6ba085508\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Dec27-U2-Sparse696-Verification-Sources-And-Separate-Accepted-Common-Nodal-Presentation/H3-U2-Independent-K-Verified-Genuine-Actual-Common-Mark-Complex-Nodal-Ambient-and-Same-Original-Owner-Polar-after-Certified-4975-Dec27.tar.xz\",\"archive_sha256\":\"83e83ec750779d1146f13bcb681c415f03a09dfa0f2fc8593eed330008f52528\",\"archive_bytes\":37408,\"objects\":[[\"U2OneOriginalListOfTheRankManyPairsDefinesItsTrueCommonNodalKernelAndEachExactPolarBeforeSenderLabellingWithoutAnyLinearPresentationSupplierDec27ReusesExactRawArbitraryFieldNodalSpacesR2\",\"delta/U2OneOriginalListOfTheRankManyPairsDefinesItsTrueCommonNodalKernelAndEachExactPolarBeforeSenderLabellingWithoutAnyLinearPresentationSupplierDec27ReusesExactRawArbitraryFieldNodalSpacesR2.olean\",\"d25b0552a5442be570c7d45924c5194ca0615d2550d437b523037235d56c0014\",115800]],\"encoding\":\"raw\"},{\"commit\":\"fdccdbb0a34c6b740fb27cb5a36b57c3932847c4\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161605540414-H3-U2-Actions-Return.tar.xz.b64.txt\",\"archive_sha256\":\"1ad68aeefe84c60c8b14af63c92915c8b480e6b7fd981d9427d69ca7dc90763b\",\"archive_bytes\":235472,\"encoding\":\"base64\",\"objects\":[[\"TheTrueUnroundedKernelBudgetForOneWholeSendingGroupAlreadyForcesTheNominalAmbientAndEveryOriginalOwnerDimensionWithoutAnySeparateFullRankOrOwnerOpenGuardsDec28\",\"accepted/TheTrueUnroundedKernelBudgetForOneWholeSendingGroupAlreadyForcesTheNominalAmbientAndEveryOriginalOwnerDimensionWithoutAnySeparateFullRankOrOwnerOpenGuardsDec28.olean\",\"620528130382d89a5272d7cc8f54f8caf7feb45cbf52b8b6127d1a63832a85ac\",null]]},{\"commit\":\"222e8126242aba5ac131fdc6a1390ab975690fd9\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161640696988-H3-U2-PA4-Actual-Original-Ordinary-Grid-Consumer-20261228.tar.xz.b64.txt\",\"archive_sha256\":\"82d795b68caf3c2d92d3cae4c02667f974f5cead9f988dd260e5b9a4fd18a4a3\",\"archive_bytes\":24392,\"encoding\":\"base64\",\"objects\":[[\"OneActuallyDirectOriginalReceiverGroupWithinTheWholeNodalAmbientPaysEveryOrdinaryOriginalGridAtZeroPrivateWithoutAnyMixedNonpayAssumptionDec28\",\"accepted/OneActuallyDirectOriginalReceiverGroupWithinTheWholeNodalAmbientPaysEveryOrdinaryOriginalGridAtZeroPrivateWithoutAnyMixedNonpayAssumptionDec28.olean\",\"6fe43dfe119ac073f4063c72b27bb6cc11a74e238204f2f4b3c999697899a42d\",null]]},{\"commit\":\"a7816f7c09fdc0313644359b17fed746d5b61779\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161646537007-H3-U2-PA5-Actual-Six-Original-Same-Mark-Row-And-Budget-20261228.tar.xz.b64.txt\",\"archive_sha256\":\"caff0d29335bbfe92db98fd5fa2c9e4c6a0d713e93b0484193685a32d05d2f3d\",\"archive_bytes\":382516,\"encoding\":\"base64\",\"objects\":[[\"EveryNativeFullRankMarkedRawOwnerMatrixAndItsDirectionAugmentationTransformEntrywiseUnderOneFieldRelabellingSoTheFullUnroundedSuccessDoesNotNeedAContinuityHypothesisDec28\",\"accepted/EveryNativeFullRankMarkedRawOwnerMatrixAndItsDirectionAugmentationTransformEntrywiseUnderOneFieldRelabellingSoTheFullUnroundedSuccessDoesNotNeedAContinuityHypothesisDec28.olean\",\"851648231b22b7e88f4d9807d2cdb67642119cdd78004766c19c603eee34334a\",null],[\"EveryOneOfTheFourLiteralBeforemarkedOwnerEquationBlocksReadsTheOriginalMarkedTensorAndAllItsTrueOwnerComponentsExactlyDec28\",\"accepted/EveryOneOfTheFourLiteralBeforemarkedOwnerEquationBlocksReadsTheOriginalMarkedTensorAndAllItsTrueOwnerComponentsExactlyDec28.olean\",\"b1083965e9b2ea0999375c76c95a5b88de6dfd548f3e012701da022d9ee8fa40\",null],[\"OnTheActualFullMarkedAnnihilatorTheSameOriginalSenderBudgetAlonePaysEveryAllRankAndOriginalOwnerDimensionInTheNativeZeroPrivateGaleConsumerDec28\",\"accepted/OnTheActualFullMarkedAnnihilatorTheSameOriginalSenderBudgetAlonePaysEveryAllRankAndOriginalOwnerDimensionInTheNativeZeroPrivateGaleConsumerDec28.olean\",\"e916c9d56b803599673809a5de4b9e8b24a5d0ad4f2020380a9129858209f4a2\",null],[\"OnlyThreeOriginalIntegerMatrixRankTestsAreNeededAtTheCanonicalAllRMarkedGaleChartAndTheirWholeTrueUnroundedPositiveMConditionIsStableUnderEveryComplexFieldSymmetryDec28\",\"accepted/OnlyThreeOriginalIntegerMatrixRankTestsAreNeededAtTheCanonicalAllRMarkedGaleChartAndTheirWholeTrueUnroundedPositiveMConditionIsStableUnderEveryComplexFieldSymmetryDec28.olean\",\"f13532ddab003e87e95dd77c47be825d86f2ad402cc103e705259368741a1238\",null],[\"TheActualPolynomialBeforeOwnerGroupMatrixOfAllTheOriginalNodalEquationsHasExactlyTheUnchangedSumOfTheActualOwnerPolarSpacesInItsPhysicalTopCoordinatesDec28\",\"accepted/TheActualPolynomialBeforeOwnerGroupMatrixOfAllTheOriginalNodalEquationsHasExactlyTheUnchangedSumOfTheActualOwnerPolarSpacesInItsPhysicalTopCoordinatesDec28.olean\",\"7e0ba7de84ceaa10b01627c12951ca4f7ec9264777aa6857c2178bb1c4b86472\",null],[\"TheKernelOfTheGenuineBeforemarkedSenderMatrixIsIsomorphicToTheOriginalSumKernelOfItsTruePolarsAtTheSameCompleteNodalMarkingDec28\",\"accepted/TheKernelOfTheGenuineBeforemarkedSenderMatrixIsIsomorphicToTheOriginalSumKernelOfItsTruePolarsAtTheSameCompleteNodalMarkingDec28.olean\",\"3cc66cd1e224c69d4c72d1cd2ef60ef76d973bfba17c48bbd77ba361b582fcda\",null]],\"verified_members\":37},{\"commit\":\"e9b6c70f51b5a2c00f6bc3083471409bd5b2133f\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161653587575-H3-U2-PA6-Actual-Original-Mixed-Grid-Consumer-20261228.tar.xz.b64.txt\",\"archive_sha256\":\"2370857169960f4810bef497eeb3c66ee95713b86dec0b7fd9ef121bc319d510\",\"archive_bytes\":49012,\"verified_members\":7,\"encoding\":\"base64\",\"objects\":[[\"AtOneTrueCommonRankManyMarkingTheExactSameOriginalLocalZeroPrivateFourteenForEveryMixedRosterAndTheUnroundedJointCardinalBudgetDirectlyCloseTheGenuineGridDec28\",\"accepted/AtOneTrueCommonRankManyMarkingTheExactSameOriginalLocalZeroPrivateFourteenForEveryMixedRosterAndTheUnroundedJointCardinalBudgetDirectlyCloseTheGenuineGridDec28.olean\",\"dd9c0b077eb5609fd7d75ed4fe0641bff952917a7584d85b82cf11e81ed5f9dd\",173408]]},{\"commit\":\"4b18f5be960106ea1f30fedc6424a5c9c581ebc5\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161633249023-H3-U2-R17-Actual-Five-Original-Regular-Transforms-20261228.tar.xz.b64.txt\",\"archive_bytes\":275904,\"archive_sha256\":\"58e61e222f0dd5516a7fade07fab9e04a23095546dd62721f80407273ba7f84c\",\"encoding\":\"base64\",\"objects\":[[\"NativeReceiverConstraintGraphRankIncreaseIsExactlyTheUnroundedAddedPhysicalSpanMinusTheSameOriginalReceiverSumWithoutChoosingAnyOwnerBasisAtVariableMarksDec28\",\"accepted/NativeReceiverConstraintGraphRankIncreaseIsExactlyTheUnroundedAddedPhysicalSpanMinusTheSameOriginalReceiverSumWithoutChoosingAnyOwnerBasisAtVariableMarksDec28.olean\",\"39a482a930234ab6a4d1f9e2637808b0bbd19d3303599d9f89fdd7d95dfd9dab\",265216],[\"EveryPermutationOfOneFixedFiniteAlgebraicallyIndependentOriginalComplexMarkTableExtendsToTheSameGroundFieldAutomorphismWithNoSecondTranscendenceBasisDec28\",\"accepted/EveryPermutationOfOneFixedFiniteAlgebraicallyIndependentOriginalComplexMarkTableExtendsToTheSameGroundFieldAutomorphismWithNoSecondTranscendenceBasisDec28.olean\",\"df5ab9f3ebbaed0bf0ecb5f9b92dd4fb1d3287ebc9f87e584f6573e778f2b374\",123280]]},{\"commit\":\"7cc003f97fab887d9d6683d2a9c48212e23af6c3\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161628239197-H3-U2-R15b-Actual-Original-Dependent-Sum-Kernel-20261228.tar.xz.b64.txt\",\"archive_bytes\":47696,\"archive_sha256\":\"26098ebe650f2a39b101630b4cf413c7c8eaa52124bc2af550b3a3790eaef266\",\"encoding\":\"base64\",\"objects\":[[\"TheKernelOfTheActualOwnerwiseSumAndTheUnroundedSenderSubmoduleInTheOriginalGridConsumerHaveExactlyTheSameLinearDirectionsDec28\",\"accepted/TheKernelOfTheActualOwnerwiseSumAndTheUnroundedSenderSubmoduleInTheOriginalGridConsumerHaveExactlyTheSameLinearDirectionsDec28.olean\",\"59e66d03a6f37adfbdde03aabe8740ae7b33d32f4b3923375efb5d7ab29d4972\",168728]]},{\"commit\":\"71e4e8532b77653e8d3ba3e089675ffba3306623\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161648716000-H3-U2-R20-Actual-Four-Original-Regular-Chart-Transforms-20261228.tar.xz.b64.txt\",\"archive_bytes\":158344,\"archive_sha256\":\"e38e93882e4511bd838f09a3ee49bf73f9017ca82db2e67d9b689bf7c46c84b3\",\"encoding\":\"base64\",\"objects\":[[\"TheActualSumOfTheOriginalOwnerSubtypeMapsHasExactlyTheirJointSpanBeforeAnySpecializationDec28\",\"accepted/TheActualSumOfTheOriginalOwnerSubtypeMapsHasExactlyTheirJointSpanBeforeAnySpecializationDec28.olean\",\"5de3af13367bea35ba305c9585c7ade8852751aa4e8f2cf9ebe9a8231c6bfb9f\",83472],[\"AFieldEquivariantActualOriginalMarkedSuccessOnOneNonemptyTrueEuclideanPatchHoldsOnEveryRelabellingOfOneAndTheSameIndependentRankManyMarkTableWithoutIntersectingThosePatchesDec28R2\",\"accepted/AFieldEquivariantActualOriginalMarkedSuccessOnOneNonemptyTrueEuclideanPatchHoldsOnEveryRelabellingOfOneAndTheSameIndependentRankManyMarkTableWithoutIntersectingThosePatchesDec28R2.olean\",\"7659246877242e429dc1e4616d8cd7ee2a6451ad2a2216066a80e559feec155b\",75768]]},{\"commit\":\"ab7083b7c0aa0a35962741b444676bd9b945edfc\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161653587714-H3-U2-PA7-Actual-Three-Original-All-r-Owner-Dim-And-Open-20261228.tar.xz.b64.txt\",\"archive_bytes\":150120,\"archive_sha256\":\"2d13af8241ebef589fca222243cfb327fdbe96bcb3036c2e4571f05a46d3e9fb\",\"encoding\":\"base64\",\"objects\":[[\"EveryActualRankManyLabelGetsExactlyItsOriginalPolarDimensionFromTheSingleRelabelledNativeSendingMatrixBudgetAndTheTrueNonfloorGeometryItselfForcesPositiveMDec28\",\"accepted/EveryActualRankManyLabelGetsExactlyItsOriginalPolarDimensionFromTheSingleRelabelledNativeSendingMatrixBudgetAndTheTrueNonfloorGeometryItselfForcesPositiveMDec28.olean\",\"8d0ffb1236c7ac96b013eae5659a9b74b21a703074e831ac3c2f290443c3b6eb\",250960],[\"OnTheEntireOriginalRankManyMarkedPairsTheRealSenderAndTopAugmentedReceiverBeforeOwnerGroupMatricesGiveOneOpenWholeMixedConditionWithoutMovingKernelOrQuotientBasesDec28\",\"accepted/OnTheEntireOriginalRankManyMarkedPairsTheRealSenderAndTopAugmentedReceiverBeforeOwnerGroupMatricesGiveOneOpenWholeMixedConditionWithoutMovingKernelOrQuotientBasesDec28.olean\",\"5fbe7a3f8d56a4bbfa2c18cab29abe6c4e6183a47d52a348f1e82804ed6a6589\",118064],[\"OneOriginalSphereInTheFullSendingTupleTurnsAllThreeNativeWholeMarkTestsIntoOneActualOpenConditionWithoutAUniformMovingKernelBasisDec28\",\"accepted/OneOriginalSphereInTheFullSendingTupleTurnsAllThreeNativeWholeMarkTestsIntoOneActualOpenConditionWithoutAUniformMovingKernelBasisDec28.olean\",\"d3f97a0fbcc1e473920ae08cc8aebd6b1b4b7024570c1cd9e84f84e25c210427\",216824]]},{\"commit\":\"e98a6677d76577ba5fa9f01ee493d878ed8dbf88\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Seven-True-Open-Rank-Original-Sender-Sphere-Receipt-Common-Spectral-Point-And-Independent-Mark-Permutation-Candidates-With-Only-Two-Exact-Previously-Verified-Raw-Inputs-Dec28.tar.xz\",\"archive_bytes\":50896,\"archive_sha256\":\"42073bc84f47df4882b51cb02d0b59b86d7f10db6585b9363d35d6b7b711869f\",\"encoding\":\"raw\",\"objects\":[[\"U2OneActualComplexReceiverPickingAllItsFiniteCoordinatesSimultaneouslyOverTheExactFiniteOriginalMarkedDataUsesOnlyTranscendenceBasisAndElementaryPolynomialRootsDec26\",\"prior/U2OneActualComplexReceiverPickingAllItsFiniteCoordinatesSimultaneouslyOverTheExactFiniteOriginalMarkedDataUsesOnlyTranscendenceBasisAndElementaryPolynomialRootsDec26.olean\",\"9a0f1d3d152b2330f8ec9fa8efe854956f6aa0cffe77409a2ff528f9680ffcd0\",123648],[\"U2TheV24TrueNonzeroProjectiveSimultaneousPrivateAndAdditionalFailureTestOnActualComplexMarksHasAnOpenGoodLocusOnEveryPhysicalFrameChartWithoutAdditionalEliminationImportsDec26\",\"prior/U2TheV24TrueNonzeroProjectiveSimultaneousPrivateAndAdditionalFailureTestOnActualComplexMarksHasAnOpenGoodLocusOnEveryPhysicalFrameChartWithoutAdditionalEliminationImportsDec26.olean\",\"dc03de195169486ac43ef0c4547ed3f4c3e9975d9426ffdcabdf18f432f7b99c\",29336]]},{\"commit\":\"a52e35939b6357d97e73aabd59676dd7b1e5650c\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161628239155-H3-U2-R16-Actual-Two-Regular-Open-Independent-Points-20261228.tar.xz.b64.txt\",\"archive_bytes\":91816,\"archive_sha256\":\"86400537e0e1c03879da0d4eaeca7dfdd32fddf73a6a1e27bcc2305980d32f97\",\"encoding\":\"base64\",\"objects\":[[\"TheActualNonemptyFullRankMarkedPatchContainsOneJointlyIndependentPhysicalTableOverItsTrueOriginalFiniteGroundDataWithAnExplicitNonzeroAffineShiftDec28\",\"accepted/TheActualNonemptyFullRankMarkedPatchContainsOneJointlyIndependentPhysicalTableOverItsTrueOriginalFiniteGroundDataWithAnExplicitNonzeroAffineShiftDec28.olean\",\"cd3c77bcca93a48730db50d1388d55803161143c4b7b27ab63ad9f1c5bb91f1c\",241864]]},{\"commit\":\"5b47574826b66bcf4abe02389081df571430add0\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161671008545-H3-U2-PA7s-Actual-All-Four-Original-Marked-Rank-Test-Row-Permutation-Dec28.tar.xz.b64.txt\",\"archive_bytes\":108308,\"archive_sha256\":\"60cd0a90c16ed555cb65236c5b8e9fb9b406a99ff85a20cd36b5b1ae295d249d\",\"encoding\":\"base64\",\"objects\":[[\"OriginalBeforeMarkedNodalRowPermutationMovesOnlyTheTrueFullMarkAndTheTwoPolarCoordinateBanksBeforeAugmentingDec28\",\"accepted/OriginalBeforeMarkedNodalRowPermutationMovesOnlyTheTrueFullMarkAndTheTwoPolarCoordinateBanksBeforeAugmentingDec28.olean\",\"609b785c250013a45de97a79c0b909f9e1bdbf50ddadca140e90ea1ba7d50b03\",289520],[\"AdjoiningASetOfNonmovingTrueCoordinateColumnsToAMatrixCommutesWithAnyPermutationOfItsActualRowsWhenThoseAddedColumnsAreFixedDec28\",\"accepted/AdjoiningASetOfNonmovingTrueCoordinateColumnsToAMatrixCommutesWithAnyPermutationOfItsActualRowsWhenThoseAddedColumnsAreFixedDec28.olean\",\"76e9b81b3da2003df127250f167058d18a628690e87963c8e8decf4ce0ba86a4\",26440],[\"TheLiteralNodalRowsAndAllTheRawAugmentedOriginalRowsTransportBeforeAnyNumericalRankOrSameDirectionKernelIsComparedDec28\",\"accepted/TheLiteralNodalRowsAndAllTheRawAugmentedOriginalRowsTransportBeforeAnyNumericalRankOrSameDirectionKernelIsComparedDec28.olean\",\"3d838cd48bdbd8f964e59483c80ca86553a1416192809c8094363a7480d65197\",44184],[\"AllThreeActualRankManyBeforemarkedTestsCommuteWithEveryOriginalRankLabelPermutationByReindexingOnlyTheRealNodalRowsAndTheOwnerConstraintsNotTheirPhysicalDirectionsDec28\",\"accepted/AllThreeActualRankManyBeforemarkedTestsCommuteWithEveryOriginalRankLabelPermutationByReindexingOnlyTheRealNodalRowsAndTheOwnerConstraintsNotTheirPhysicalDirectionsDec28.olean\",\"5fa4ad3259ebebcbc8cb3f769c932dd77c50f025c6879d43c3b8f658447a483f\",73232]]},{\"commit\":\"cba0529a48e30e05d4d41595972a846e5332e805\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161665314695-H3-U2-PA7r-Actual-One-Original-Row-Relabel-20261228.tar.xz.b64.txt\",\"archive_bytes\":10688,\"archive_sha256\":\"7cb15617dd4513465fdd09b433b9b5a24d25fb168844d9712df7c5d48643ddfe\",\"encoding\":\"base64\",\"objects\":[[\"ReindexingOnlyTheTrueRowsOfAnyFiniteComplexMatrixLeavesTheKernelOfEachUnchangedActualColumnDirectionFixedDec28\",\"accepted/ReindexingOnlyTheTrueRowsOfAnyFiniteComplexMatrixLeavesTheKernelOfEachUnchangedActualColumnDirectionFixedDec28.olean\",\"27993757bf37ec8f6870fc8629bc5cae5f765714a62434ad27a4f5cfb88a73cb\",29512]]},{\"commit\":\"7f7efd297709ff49e6465c7213dfa602f2f55262\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161679274593-H3-U2-PA8t-Actual-Three-Original-PZero-Quadratic-Core-Genuine-Coefficient-Family-And-Reverse-Receiver-Shapes-Dec28.tar.xz.b64.txt\",\"archive_bytes\":314392,\"archive_sha256\":\"d4a7ac6ffa89f3ff5f1464161b890f4b09e21ba33be6ddb6b3dc89c1c8c2a1fa\",\"encoding\":\"base64\",\"objects\":[[\"AtEveryTrueNonfloorOriginalHighDefectAtLeastFiveAllOfTheZeroPrivatePaperMarkAndRemainderCeilingsAreEquivalentToOneExactUnroundedAxisQuadraticDec28\",\"accepted/AtEveryTrueNonfloorOriginalHighDefectAtLeastFiveAllOfTheZeroPrivatePaperMarkAndRemainderCeilingsAreEquivalentToOneExactUnroundedAxisQuadraticDec28.olean\",\"96e11459a40d56d6bcf3278d17c47fdd1af3c0611a954c76bc887b84b03611b7\",null],[\"AtTheSameRankManyOriginalPairsTheOriginalNodalFourPaymentsGiveAllThreeActualSenderReceiverAndAugmentedBeforeOwnerGroupTestsInTheReverseDirectionBeforeAnyOtherLabelIsChosenDec28\",\"accepted/AtTheSameRankManyOriginalPairsTheOriginalNodalFourPaymentsGiveAllThreeActualSenderReceiverAndAugmentedBeforeOwnerGroupTestsInTheReverseDirectionBeforeAnyOtherLabelIsChosenDec28.olean\",\"7e55f443bf083d4a3d470c45e956a519e8ec8c48c17a01581e41f981c0a86e8d\",null],[\"FlatteningTheActualOriginalMarkedOwnerCoefficientFamilyReadsItsGenuineSumAndAnnihilationEquationsWithoutAnyLargeInferredSubmoduleCastDec28\",\"accepted/FlatteningTheActualOriginalMarkedOwnerCoefficientFamilyReadsItsGenuineSumAndAnnihilationEquationsWithoutAnyLargeInferredSubmoduleCastDec28.olean\",\"9923ede9e2c00ff793cafad4c2557ab9339c412420b484c72fa2887b5ec47961\",null]]},{\"commit\":\"9d978f8039d51587c967c99af6039c6db1a0026c\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161624949832-H3-U2-PA3-Actual-Last-All-r-Original-Nodal-Equivalence-20261228.tar.xz.b64.txt\",\"archive_bytes\":138152,\"archive_sha256\":\"fdeb80ee34de8cfa6011aa39a06e1b5cbba9204d26a60c874d00774bb662242b\",\"encoding\":\"base64\",\"objects\":[[\"TheVerySameAllRankMarkedAmbientEquivalenceTakesTheTruePostmarkSenderAndReceiverToTheirNativeQuotientFourteenWithBothUnroundedDimensionsPreservedDec28\",\"accepted/TheVerySameAllRankMarkedAmbientEquivalenceTakesTheTruePostmarkSenderAndReceiverToTheirNativeQuotientFourteenWithBothUnroundedDimensionsPreservedDec28.olean\",\"191af2392c0d91b26735a5f3ea24e4f348536fa4880602111f09774cb195474d\",null]]},{\"commit\":\"b0e0f8afad1e1277fc7dfe31d254d4e72265d821\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161612224211-H3-U2-R13-Actual-First-Two-Unrounded-Preland-20261228.tar.xz.b64.txt\",\"archive_bytes\":101564,\"archive_sha256\":\"1ef882665902b4f24a34dc3ccd25870314ea4a1a733d962398378e1bc7bb5a2d\",\"encoding\":\"base64\",\"objects\":[[\"AllUnroundedAmountsOfTheActualPostcutReceiverAndItsDirectionAugmentedColumnsFollowFromTheSeparateOriginalRanksAndTheSingleBlockGraphWithoutChoosingAFrameForTheMovingKernelsDec28\",\"accepted/AllUnroundedAmountsOfTheActualPostcutReceiverAndItsDirectionAugmentedColumnsFollowFromTheSeparateOriginalRanksAndTheSingleBlockGraphWithoutChoosingAFrameForTheMovingKernelsDec28.olean\",\"c237798c2a30effbc17262dfdac5ff87ea5e311d9bdb76d9b32b74ab4d78ddcb\",null]]},{\"commit\":\"fd02795398fe1abbbfce3220575d1e23ead795ec\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161665314692-H3-U2-PA8r-Actual-One-Original-Beforeowner-Top-Range-20261228.tar.xz.b64.txt\",\"archive_bytes\":107352,\"archive_sha256\":\"0f735b52dfd2c096ecc412dc5b499fb4f8264284d2ead0960920ba16c19e8cf2\",\"encoding\":\"base64\",\"objects\":[[\"TheRealSameMarkedOriginalNodalOwnerSumInTheGaleGridConsumerIsExactlyTheTopOnlyPullbackOfTheActualBeforeOwnerGroupPolynomialMatrixAndItsAugmentedRankPaysFourteenDec28\",\"accepted/TheRealSameMarkedOriginalNodalOwnerSumInTheGaleGridConsumerIsExactlyTheTopOnlyPullbackOfTheActualBeforeOwnerGroupPolynomialMatrixAndItsAugmentedRankPaysFourteenDec28.olean\",\"04a249958a9a91aec08c691cb59802dabe9c806e1626277c2eac2087b2046778\",null]]},{\"commit\":\"5b47574826b66bcf4abe02389081df571430add0\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161671008438-H3-U2-PA8s-Actual-Two-Original-Coefficient-Sum-And-Beforeowner-Augmented-Range-Dec28.tar.xz.b64.txt\",\"archive_bytes\":34692,\"archive_sha256\":\"11b2fe6dabaebc26a3c946b73ae5f19aad890c3565b6b8c3561fbedeff5f1cd5\",\"encoding\":\"base64\",\"objects\":[[\"AZeroSumOfTrueOriginalNodalAnnihilatorElementsEvaluatesToTheSameZeroAtEveryOneOfTheActualCoefficientPairsWithoutRewritingTheLargeKernelDec28\",\"accepted/AZeroSumOfTrueOriginalNodalAnnihilatorElementsEvaluatesToTheSameZeroAtEveryOneOfTheActualCoefficientPairsWithoutRewritingTheLargeKernelDec28.olean\",\"414c7555c69f08586a1ab5d2c74b66e7b1e94327dd0e2b84d0056e47db2b7047\",null],[\"TheTrueOriginalDirectionAugmentedBeforeOwnerGroupHasExactlyTheOriginalRangePlusTheTopOfEveryPhysicalComponentAtTheSameRankManyMarksBeforeReadingItsFourteenDec28\",\"accepted/TheTrueOriginalDirectionAugmentedBeforeOwnerGroupHasExactlyTheOriginalRangePlusTheTopOfEveryPhysicalComponentAtTheSameRankManyMarksBeforeReadingItsFourteenDec28.olean\",\"a502393cc9927e103753c0a60d4561bff9833daee90e5d645550e91e9f7e4eec\",null]]},{\"commit\":\"2c8e74b21f3585167f29bf283c633d5adcfe8869\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161656783510-H3-U2-R21-Actual-Two-Original-Regular-Principal-And-Dimensions-20261228.tar.xz.b64.txt\",\"archive_bytes\":121480,\"archive_sha256\":\"43c6ea2198d07d4b02e5d0bef5503ef1518da9bd700c1e5281ff19d7d3458f88\",\"verified_members\":13,\"encoding\":\"base64\",\"objects\":[[\"BothSmallAndFullFreeChartSuppliersPayTheSameTrueOriginalSendingKernelDimensionFromTheirActualSpanningOriginalOwnersAndNothingElseDec28\",\"accepted/BothSmallAndFullFreeChartSuppliersPayTheSameTrueOriginalSendingKernelDimensionFromTheirActualSpanningOriginalOwnersAndNothingElseDec28.olean\",\"462f8e42b7074b0f2c21c62d43690a989905c9accebf7df0a3467233e9547299\",null]]},{\"commit\":\"fa0f289b8b1705f4d5139026b526e81e18c7dff9\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161689567955-H3-U2-PA8u-Actual-Two-Original-Unrounded-Physical-Beforeowner-Forward-And-Reverse-At-The-Same-Full-Rank-Mark-20261228.tar.xz.b64.txt\",\"archive_bytes\":245580,\"archive_sha256\":\"d2fdb1ab69f862222336150c4fd5459d83fe3c827601c702aa614842c2e9efb9\",\"verified_members\":13,\"encoding\":\"base64\",\"objects\":[[\"OneOriginalFullMarkAmbientIsomorphismAndItsFourUnroundedPostcutBillsSupplyTheTrueThreeBeforeownerTestsAndTheOrdinaryReceiverDirectnessAtThatVerySameOriginalMarkDec28\",\"accepted/OneOriginalFullMarkAmbientIsomorphismAndItsFourUnroundedPostcutBillsSupplyTheTrueThreeBeforeownerTestsAndTheOrdinaryReceiverDirectnessAtThatVerySameOriginalMarkDec28.olean\",\"015201abd01da99b3ed4336234453d1981643e541e31f444bb670a74576b8e6e\",null],[\"OnOneOriginalMarkingTheThreeActualBeforeOwnerGroupTestsGiveTheSameNativeGaleKernelDimensionReceiverQuotientAndEveryTrueUnroundedFourteenForThatRosterDec28\",\"accepted/OnOneOriginalMarkingTheThreeActualBeforeOwnerGroupTestsGiveTheSameNativeGaleKernelDimensionReceiverQuotientAndEveryTrueUnroundedFourteenForThatRosterDec28.olean\",\"56064b46c04a92f319ac17f077c5a7cfa58d65393a548b35a2035c2fdafd551b\",null]]},{\"commit\":\"b755ef79b2f952cb6d9b0123c9021fad34469998\",\"path\":\"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161721336775-H3-U2-PA9i-Actual-Original-Small-PZero-Strict-Rectangular-Critical-Grid-On-Every-Native-Axis-And-Two-Original-Critical-Arithmetic-Terms-Dec28.tar.xz.b64.txt\",\"archive_bytes\":151744,\"archive_sha256\":\"2e5fe05d1397a6324b26a9c5fbe9fcf4a93e1240031ae60934e4afae748f1c00\",\"verified_members\":23,\"encoding\":\"base64\",\"objects\":[[\"PortableTwoPreviouslyCheckedOriginalCriticalRankAndCorrectUnroundedVolumeOnTheSameTargetAndCoverageDec28\",\"accepted/PortableTwoPreviouslyCheckedOriginalCriticalRankAndCorrectUnroundedVolumeOnTheSameTargetAndCoverageDec28.olean\",\"977c8d00713d636150c6f017a623f540c6fe7fa690da94f0e8bd9f8a9e0f3c99\",221024]]}]")
# Append only actually accepted PA8v and terminal common Grid proof
# pinned by the U2 lane; a missing provider is a fail-closed stop.
shared_old+=[{"commit":"c875f906ac72d36b710fdd56f7304f7b095b1b29","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161696540925-H3-U2-PA8v-Actual-Four-Including-The-True-Zero-Private-Integer-Chart-To-One-Original-Rank-Many-Mark-Witness-And-All-Permutations-To-Mixed-Grid-Dec28.tar.xz.b64.txt","archive_bytes":324084,"archive_sha256":"c40174117826455c342591febd968ed107f9674f1f0947184e0b24661198765c","verified_members":25,"encoding":"base64","objects":[["OneActualGenuineThreeTestNodalMarkingProducesAnIdenticalOriginalRankManyMarkArrayWhereEveryPermutationKeepsAllUnroundedSenderReceiverAndAugmentedTestsDec28","accepted/OneActualGenuineThreeTestNodalMarkingProducesAnIdenticalOriginalRankManyMarkArrayWhereEveryPermutationKeepsAllUnroundedSenderReceiverAndAugmentedTestsDec28.olean","a4da6338b39a76b2091c39e6a73fff20323c7e11d5be83a71447e461def1393f",57896],["OneCommonOriginalRankManyCoefficientListPassingPreciselyTheThreeGenuineUnroundedMatrixTestsForEveryOrderedOwnerPairReturnsTheActualZeroPrivateV24GridDec28","accepted/OneCommonOriginalRankManyCoefficientListPassingPreciselyTheThreeGenuineUnroundedMatrixTestsForEveryOrderedOwnerPairReturnsTheActualZeroPrivateV24GridDec28.olean","22701d684d6b616fd20c4aa642da3827bca5088802118b8d05e2f9841868b687",301176]]},{"commit":"7c207247155b7a93922400c0a32db12b42f25ae4","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161702568545-H3-U2-PA9g-Actual-One-Canonical-Unrounded-Three-Test-Witness-To-Original-Mixed-Grid-On-The-Same-Full-Mark-Table-Dec28.tar.xz.b64.txt","archive_bytes":14840,"archive_sha256":"9e932fe89dfdd72314c5200b2d7d5777f54acb7cf90f1c50cc6ce564855665af","verified_members":7,"encoding":"base64","objects":[["OneCanonicalAllRankMixedPhysicalWitnessOfTheThreeOriginalScopeTestsGivesOneCommonTableForEveryOrderedOwnerRosterAndPaysTheUnroundedZeroPrivateGridDec28","accepted/OneCanonicalAllRankMixedPhysicalWitnessOfTheThreeOriginalScopeTestsGivesOneCommonTableForEveryOrderedOwnerRosterAndPaysTheUnroundedZeroPrivateGridDec28.olean","38e975f5bf536b01b547c4b368b5f4b08d327e072a3f00d25223bcaeda801095",41256]]},{"commit":"bd333e9e9c3f092601467662bf13ca9fcb7cd01d","path":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161709628793-H3-U2-PA9h-Actual-Three-True-SMALL-Zero-Private-Paper-661-Grids-At-Original-Rank-Many-Marks-Both-Mixed-And-Ordinary-With-No-Geometric-Supplier-Dec28.tar.xz.b64.txt","archive_bytes":141772,"archive_sha256":"fae496fbbc90a2c65d9968844eb87909fb8f029eaa8c8695162eb761e1dde30d","verified_members":19,"encoding":"base64","objects":[["AnActualSingleFullMarkedCanonicalThreeTestAndReceivingWitnessPaysTheOriginalCriticalGridForBothTheOrdinaryAndGenuinelyMixedRowDistributionDec28","accepted/AnActualSingleFullMarkedCanonicalThreeTestAndReceivingWitnessPaysTheOriginalCriticalGridForBothTheOrdinaryAndGenuinelyMixedRowDistributionDec28.olean","8912dea1e580b5444a73490c45df9575c955417defaaaaf08be3fd10c4ff4c43",339592],["OneFullOriginalMarkedPZeroPhysicalIsomorphismAndAllFourTrueBudgetsPayTheActualGridForEveryOrdinaryOrMixedRowCountWithoutAssumingThatTheOldWidthsFailDec28","accepted/OneFullOriginalMarkedPZeroPhysicalIsomorphismAndAllFourTrueBudgetsPayTheActualGridForEveryOrdinaryOrMixedRowCountWithoutAssumingThatTheOldWidthsFailDec28.olean","7e95dd1ff902d1d0152d5ab2fd19b4eac50415638b5e390b73c61936cb4b1a7c",63568]]}]
(w/'results'/'EXACT-COMMON-GRID-ORIGINAL-DONOR-LOCATORS.json').write_text(json.dumps(shared_old,indent=2)+'\n')
# Actual existing R21 and R20 headers require exactly this direct raw chain;
# the R15b kernel module is a standard-only parent, already in donor locators.
normal={
 'TheKernelOfTheActualOwnerwiseSumAndTheUnroundedSenderSubmoduleInTheOriginalGridConsumerHaveExactlyTheSameLinearDirectionsDec28',
 'TheActualSumOfTheOriginalOwnerSubtypeMapsHasExactlyTheirJointSpanBeforeAnySpecializationDec28',
 'BothSmallAndFullFreeChartSuppliersPayTheSameTrueOriginalSendingKernelDimensionFromTheirActualSpanningOriginalOwnersAndNothingElseDec28'
}
for a in shared_old:
 b=get(a['commit'],a['path'])
 if a['encoding']=='base64':b=base64.b64decode(b''.join(b.split()),validate=True)
 assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256'],a['path']
 fs=safe_old_archive(b)
 if 'verified_members'in a:assert len(fs)-1==a['verified_members']
 if a['archive_sha256']=='2e5fe05d1397a6324b26a9c5fbe9fcf4a93e1240031ae60934e4afae748f1c00':
  ac=json.loads(fs['receipt.json']);st=next(x for x in ac['stages'] if x['module']=='PortableTwoPreviouslyCheckedOriginalCriticalRankAndCorrectUnroundedVolumeOnTheSameTargetAndCoverageDec28')
  assert st['accepted'] and st['objectSHA']=='977c8d00713d636150c6f017a623f540c6fe7fa690da94f0e8bd9f8a9e0f3c99'
  assert [p['phase']for p in st['phases']]==['generator-strict','kernel-replay-doCheck','audit','independent-K']
  assert all(p['exit']==0 for p in st['phases']) and st['phases'][1]['kernel_doCheck_true'] and st['phases'][1]['exact_raw_original_decls_added']==12
  assert set(st['phases'][2]['exact_type_ascriptions'])=={'RectangularH3.Gale.m2_true_ceil_pays_712_1011','RectangularH3.Backwards107.YearEnd.actual_high_original_width_pays_its_unrounded_volume_dec28'}
  assert all(set(a.strip() for a in v.replace('\n',' ').split(','))<={'propext','Classical.choice','Quot.sound'} for v in st['phases'][2]['axioms'].values())
  for n,h in [('Coverage','1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c'),('GridBase','7c75bd33d8ce38144d0c01e30db03a1d229ed1872ad37072c54f0af8a12a39a8'),('Target','cd8f49b7c670720a7ada739bb769c6f6ddec1083e559914d3f3ca3e7abc73a12')]:
   assert H((donor/(n+'.olean')).read_bytes())==h
  print('REUSED_ACTUAL_PORTABLE_ORIGINAL_TWO_ARITHMETIC_ROOTS_AND_12-DECL-BODY_WITH_SAME_COVERAGE_GRIDBASE_TARGET',flush=True)
 for stem,member,sha,sz in a['objects']:
  raw=fs[member];assert H(raw)==sha and (sz is None or len(raw)==sz),stem
  dest=donor/(stem+'.olean')
  if dest.exists():assert dest.read_bytes()==raw,stem
  else:dest.write_bytes(raw)
  if stem in normal:
   dest=w/'results'/(stem+'.olean')
   if dest.exists():assert dest.read_bytes()==raw
   else:dest.write_bytes(raw)
 print('REUSED_EXACT_ORIGINAL_COMMON_GRID_ARCHIVE',a['archive_sha256'],len(a['objects']),flush=True)
# One final source and its original theorem-constant exact replay generator.
b=base64.b64decode(b''.join(get('84225838695c32d7f89f722bbe402ab3fe9715bd',ROOT+'U3-FullWidthFreePZero-Actual-Preland-Dec28/H3-Free-PZero-Final-Exact-Positive-Free-Original-Grid-Supplier-Source-WIP-Common-Grid-And-High-Arithmetic-Selector-R21-K-Parents-Dec28.tar.xz.b64').split()),validate=True)
assert len(b)==5668 and H(b)=='35029b6d8c1b6ca399fd2d5ff18b6d27312d5b048c326c67ae9ce308104b7774'
fs=unpack(b);assert len(fs)-1==6
for n,raw in fs.items():
 if n=='SHA256SUMS':continue
 dest=cap/n;assert not dest.exists();dest.write_bytes(raw)
# Exact same final theorem type; qualify consumed original constants to
# avoid the already observed selected-environment name-resolution issue.
# autoImplicit false strengthens the frontend check against accidental
# hypotheses; no new assumption or different lemma is introduced.
fixes=json.loads("[{\"name\":\"ActualOriginalUnroundedPaper661PZeroSupplierForTheGenuinePositiveFreeFullWidthBranchOfStrictRectangularH3Dec28R2.lean\",\"old\":\"619fed22005a9fb91b1ba7eb5aba56be683d4e2794ceab4f9f5e8e1001286a84\",\"new\":\"2948d80bf82685188a6dbbe86f0da746bb61c64973461af0130ee1699605d033\",\"text\":\"import ActualV24FullWidthFreePZeroProducesOneEntireCriticalRankTableAndTheTrueOwnerDimensionSenderFullSpanReceiverDirectnessAndEveryFourteenForTheCommonRootConsumerDec28R2\\nimport BothSmallAndFullFreeChartSuppliersPayTheSameTrueOriginalSendingKernelDimensionFromTheirActualSpanningOriginalOwnersAndNothingElseDec28\\nimport SelectedActualOriginalCommonGridAndHighArithmeticOnCheckedOneFullFreePhysicalRosterDec28\\n\\nset_option autoImplicit false\\n\\nnamespace RectangularH3.Backwards107.YearEnd\\nnoncomputable section\\n\\n/-- Actual full-width positive-free branch of the exact original paper\\n6.61 p=0 supplier. No native-nonpay guard is inserted: both the ordinary\\nand mixed row counts use the same genuine r original marks. The other\\nbranch a−3≤b−d−1 is the small/f=0 supplier handled separately. -/\\ntheorem actual_original_unrounded_paper_661_pzero_supplier_on_the_true_positive_free_full_width_branch_dec28\\n    {a b c d:ℕ}(st:RectangularH3.Strict a b c)(_seam:RectangularH3.L a b<c)(ha:5≤a)(dp:2≤d)\\n    (de:RectangularH3.deficit a b c=RectangularH3.L a b+d)(positiveFree:b-d-1<a-3):\\n    let E:=RectangularH3.deficit a b c;let m:=E/d;let s:=E%d\\n    0<s→s<d→d+2≤b→2≤min (a-3) (b-d-1)→\\n       s≤m→d-s≤m-s+1→2*m+1≤b→RectangularH3.GridSpan a b c (RectangularH3.expected a b c):=by\\n  classical\\n  intro E m s sp sd roof ub fill fit room\\n  let u:=b-d-1\\n  let f:=a-3-u\\n  let B:=b-1\\n  let r:=RectangularH3.expected a b c\\n  let h:=r-c\\n  have mp:0<m:=by omega\\n  have up:2≤u:=le_trans ub (Nat.min_le_right _ _)\\n  have fp:0<f:=by change 0<a-3-u;omega\\n  have shapeA:a=3+(u+f):=by dsimp only [f];omega\\n  have shapeB:b=B+1:=by dsimp only [B];omega\\n  have dim:B=d+u:=by dsimp only [B,u];omega\\n  have trueE:E=a+b-2+d:=de\\n  have highE:E=2*(B+1)+f:=by dsimp only [u,f,B];omega\\n  have hseam:E=d+(3+(u+f)+(B+1)-2):=by omega\\n  have div:E=s+d*m:=(Nat.mod_add_div E d).symm\\n  have mass:E=m*d+s:=div.trans (by ac_rfl)\\n  have sz:r+E=a*b:=(RectangularH3.Gale.m2_true_ceil_pays_712_1011 st).1\\n  have size:r+E=(3+(u+f))*(B+1):=by rw [←shapeA,←shapeB];exact sz\\n  have cap:E*c≤r*(RectangularH3.L a b):=(RectangularH3.Gale.m2_true_ceil_pays_712_1011 st).2\\n  have posE:0<E:=by omega\\n  have cr:c≤r:=by\\n    apply Nat.le_of_mul_le_mul_left (c:=E) _ posE\\n    calc\\n      E*c≤r*RectangularH3.L a b:=cap\\n      _≤r*E:=Nat.mul_le_mul_left r (by change a+b-2≤E;omega)\\n      _=E*r:=Nat.mul_comm _ _\\n  have bill:h+c=r:=Nat.sub_add_cancel cr\\n  have bal:r*d≤h*E:=calc\\n     r*d=d*r:=Nat.mul_comm _ _\\n     _≤E*h:=RectangularH3.Backwards107.YearEnd.actual_high_original_width_pays_its_unrounded_volume_dec28 st de\\n     _=h*E:=Nat.mul_comm _ _\\n  obtain ⟨x,y,pos,iso,K,same,dims,full,rd,direct,all⟩:=\\n    RectangularH3.Gale.Actual6110.actual_v24_full_width_free_pzero_has_one_full_original_critical_mark_table_and_the_true_owner_equivalence_sender_full_span_receiver_directness_and_all_fourteen_dec28\\n      (s:=s) highE dim size (by omega) dp up mass sd.le fill fit (by omega)\\n  have Vdim:_root_.Module.finrank ℂ (Fin E→ℂ)=m*d+s:=by rw [Module.finrank_pi,Fintype.card_fin,mass]\\n  obtain ⟨zd,qd,di,pay⟩:=\\n    RectangularH3.Gale.AllTrueRawUnroundedBeforeSpectrumDec28.the_actual_sender_span_receiver_rank_and_each_unprojected_nonzero_direction_pay_exactly_the_four_original_bills_in_both_chart_presentations_dec28\\n      Vdim K (fun i=>dims (.inl i)) full rd direct all\\n  have grid:RectangularH3.GridSpan (3+(u+f)) (B+1) c r:=\\n    RectangularH3.Nodal.ArbitraryUnroundedOwnerRowsDec28.the_same_one_full_native_marked_roster_with_all_four_original_zero_private_bills_pays_the_true_grid_even_if_the_critical_row_count_is_ordinary_dec28\\n      (show 2≤3+(u+f) by omega) (show 2≤B+1 by omega) mp sd mass hseam size bill bal x y pos iso K same zd qd di pay\\n  rw [←shapeA,←shapeB] at grid\\n  exact grid\\n\\nend\\nend RectangularH3.Backwards107.YearEnd\\n\"},{\"name\":\"ActualOriginalUnroundedPaper661PZeroSupplierForTheGenuinePositiveFreeFullWidthBranchOfStrictRectangularH3Dec28R2.audit.lean\",\"old\":\"14ae4147f6cb40ca362abb9f69344c4f1dfb57c61db6091c4ee984bb77e53f66\",\"new\":\"8312592039425b3cb4bb07792d4963cdc97f73ea2cf22a1bf2fc4d87be9e7394\",\"text\":\"import ActualOriginalUnroundedPaper661PZeroSupplierForTheGenuinePositiveFreeFullWidthBranchOfStrictRectangularH3Dec28R2\\nset_option autoImplicit false\\n\\nnamespace RectangularH3.Backwards107.YearEnd\\n#check (@actual_original_unrounded_paper_661_pzero_supplier_on_the_true_positive_free_full_width_branch_dec28 :\\n ∀ {a b c d:ℕ}(_st:RectangularH3.Strict a b c)(_seam:RectangularH3.L a b<c)(_ha:5≤a)(_dp:2≤d)\\n    (_de:RectangularH3.deficit a b c=RectangularH3.L a b+d)(_positiveFree:b-d-1<a-3),\\n    let E:=RectangularH3.deficit a b c;let m:=E/d;let s:=E%d;\\n    0<s→s<d→d+2≤b→2≤min (a-3) (b-d-1)→s≤m→d-s≤m-s+1→2*m+1≤b→RectangularH3.GridSpan a b c (RectangularH3.expected a b c))\\n#print axioms actual_original_unrounded_paper_661_pzero_supplier_on_the_true_positive_free_full_width_branch_dec28\\nend RectangularH3.Backwards107.YearEnd\\n\"}]")
for q in fixes:
 dest=cap/q['name'];assert H(dest.read_bytes())==q['old'] and H(q['text'].encode())==q['new']
 dest.write_text(q['text'])
(w/'results'/'FINAL-ORIGINAL-EXACT-NAME-ELABORATION-PREFLIGHT.json').write_text(json.dumps([{k:v for k,v in q.items()if k!='text'}for q in fixes],indent=2)+'\n')
print('FINAL_FREE_PZERO_SELECTED_COMMON_DONOR_EXACT_INPUTS',len(list(donor.glob('*.olean'))),flush=True)


FINALFETCH
# Stage1–11 actual and exact selected 138/33/physical originals retained.
# Only required common theorem/arithmetic proof bodies are selected,
# then a single ordinary frontend pays the actual free GridSpan.
final=ActualOriginalUnroundedPaper661PZeroSupplierForTheGenuinePositiveFreeFullWidthBranchOfStrictRectangularH3Dec28R2
selend=SelectedActualOriginalCommonGridAndHighArithmeticOnCheckedOneFullFreePhysicalRosterDec28
genend=KernelSelectActualOriginalCommonGridAndHighArithmeticOnCheckedOneFullFreePhysicalRosterDec28
auditend=AuditSelectedActualFreeNativeFinalGridRootsDec28
cp "$CAP/$final.lean" "$CAP/$final.audit.lean" "$CAP/$selend.requested-original-decls.txt" "$CAP/$genend.lean" "$CAP/$auditend.lean" "$R/"
printf '%s\n%s\n' "$m11" "BothSmallAndFullFreeChartSuppliersPayTheSameTrueOriginalSendingKernelDimensionFromTheirActualSpanningOriginalOwnersAndNothingElseDec28" > "$selend.parent-imports.txt"
(for f in "$CAP"/spectral-donor/*.olean "$CAP"/base/raw/*.olean;do printf '%s\t%s\n' "$(basename "$f" .olean)" "$f";done) > final-grid-exact-original-raw-providers.tsv
export H3_VERIFIED_REAL_PROVIDERS="$R:$CAP/base/raw:$STDPATH:$RV"
if ! /usr/bin/time -v timeout 240 "$fixed_bin/lean" -j1 -M5500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$genend.lean" > FINAL-GENERATOR-STRICT.log 2>&1;then tail -120 FINAL-GENERATOR-STRICT.log;exit 91;fi
if ! /usr/bin/time -v timeout 900 "$fixed_bin/lean" -j1 -M6500 --run "$genend.lean" "$selend.parent-imports.txt" final-grid-exact-original-raw-providers.tsv "$selend.requested-original-decls.txt" "$CAP/all-previous-actual-original-selected-names.txt" "$selend" "$R/$selend.olean" > FINAL-EXACT-KERNEL-REPLAY.log 2>&1;then tail -200 FINAL-EXACT-KERNEL-REPLAY.log;exit 92;fi
grep -E 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE [1-9][0-9]*|ORIGINAL_REQUIRED' FINAL-EXACT-KERNEL-REPLAY.log
emit_final_selected_candidate() {
 local fail="$1" d="$W/final-selected-candidate" outname artifact
 mkdir "$d"
 cp "$selend.olean" "$selend.olean.selected.tsv" "$selend.olean.compared.tsv" "$selend.requested-original-decls.txt" "$selend.parent-imports.txt" "$genend.lean" "$auditend.lean" "$R/EXACT-COMMON-GRID-ORIGINAL-DONOR-LOCATORS.json" FINAL-GENERATOR-STRICT.log FINAL-EXACT-KERNEL-REPLAY.log CAPSULE-PIN.txt "$d/"
 for f in FINAL-SELECTED-INDEPENDENT-K.log FINAL-SELECTED-TYPE-AXIOMS.log FINAL-SELECTED-TYPES-AXIOMS.json;do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 sha256sum "$m11.olean" > "$d/EXACT-TRUE-PHYSICAL-PARENT.txt"
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: exact doCheck replay succeeded; unresolved $fail." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-selected-candidate-sums";cp "$W/final-selected-candidate-sums" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Selected-Original-Common-Grid-For-Free-PZero-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
if ! /usr/bin/time -v timeout 900 "$fixed_bin/leanchecker" -v "$selend" > FINAL-SELECTED-INDEPENDENT-K.log 2>&1;then tail -160 FINAL-SELECTED-INDEPENDENT-K.log;emit_final_selected_candidate K;exit 93;fi
grep -F "replaying $selend" FINAL-SELECTED-INDEPENDENT-K.log
if ! /usr/bin/time -v timeout 360 "$fixed_bin/lean" -j1 -M6500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$auditend.lean" > FINAL-SELECTED-TYPE-AXIOMS.log 2>&1;then tail -160 FINAL-SELECTED-TYPE-AXIOMS.log;emit_final_selected_candidate TYPE-AXIOMS;exit 94;fi
if ! python3 - "$selend" "$auditend" <<'FINALSELECTAUDIT'
import re,json,sys
from pathlib import Path
s=Path('FINAL-SELECTED-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
want=set(Path(sys.argv[1]+'.requested-original-decls.txt').read_text().splitlines());assert len(want)==3
found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip()for x in a.split(',')if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want and Path(sys.argv[2]+'.lean').read_text().count('#check @')==len(want)
Path('FINAL-SELECTED-TYPES-AXIOMS.json').write_text(json.dumps({'exact_original_constantinfo_types':len(want),'printed_original_types':len(want),'axioms':found,'all_original_proof_terms_preserved':True},indent=2)+'\n')
FINALSELECTAUDIT
then emit_final_selected_candidate AXIOM-RECEIPT;exit 95;fi
sd="$W/returned-selected-final";mkdir "$sd"
cp "$selend.olean" "$selend.olean.selected.tsv" "$selend.olean.compared.tsv" "$selend.requested-original-decls.txt" "$selend.parent-imports.txt" "$genend.lean" "$auditend.lean" FINAL-GENERATOR-STRICT.log FINAL-EXACT-KERNEL-REPLAY.log FINAL-SELECTED-INDEPENDENT-K.log FINAL-SELECTED-TYPE-AXIOMS.log FINAL-SELECTED-TYPES-AXIOMS.json EXACT-COMMON-GRID-ORIGINAL-DONOR-LOCATORS.json FINAL-EXACT-PHYSICAL-PARENTS-IMMUTABLE-RESTORE.json FINAL-ORIGINAL-EXACT-NAME-ELABORATION-PREFLIGHT.json CAPSULE-PIN.txt standard-facets.log "$sd/"
sha256sum "$m11.olean" > "$sd/EXACT-TRUE-PHYSICAL-PARENT.txt"
(cd "$sd";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-selected-sums";cp "$W/final-selected-sums" SHA256SUMS
outname=H3-Actual-Final-Selected-Original-Common-Grid-and-High-PZero-Volume-Exact-Proof-DoCheck-And-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
emit_final_frontend_candidate() {
 local fail="$1" d="$W/final-frontend-candidate" outname artifact
 mkdir "$d";cp "$final.olean" "$final.lean" "$final.audit.lean" "$final-STRICT.log" CAPSULE-PIN.txt "$d/"
 for f in "$final-INDEPENDENT-K.log" "$final-TYPE-AXIOMS.log" "$final-EXACT-TYPES-AXIOMS.json";do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 sha256sum "$m11.olean" "$selend.olean" > "$d/EXACT-PHYSICAL-AND-GRID-PARENTS.txt"
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: ordinary strict passed; unresolved $fail." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-frontend-candidate-sums";cp "$W/final-frontend-candidate-sums" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Actual-Original-Positive-Free-PZero-Grid-Supplier-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
if ! /usr/bin/time -v timeout 420 "$fixed_bin/lean" -j1 -M6500 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$final.olean" "$final.lean" > "$final-STRICT.log" 2>&1;then tail -180 "$final-STRICT.log";exit 96;fi
if ! /usr/bin/time -v timeout 900 "$fixed_bin/leanchecker" -v "$final" > "$final-INDEPENDENT-K.log" 2>&1;then tail -160 "$final-INDEPENDENT-K.log";emit_final_frontend_candidate K;exit 97;fi
grep -F "replaying $final" "$final-INDEPENDENT-K.log"
if ! /usr/bin/time -v timeout 360 "$fixed_bin/lean" -j1 -M6500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$final.audit.lean" > "$final-TYPE-AXIOMS.log" 2>&1;then tail -160 "$final-TYPE-AXIOMS.log";emit_final_frontend_candidate TYPE-AXIOMS;exit 98;fi
if ! python3 - "$final" <<'FINALFRONTENDAUDIT'
import re,json,sys
from pathlib import Path
m=sys.argv[1];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
want='RectangularH3.Backwards107.YearEnd.actual_original_unrounded_paper_661_pzero_supplier_on_the_true_positive_free_full_width_branch_dec28'
r={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip()for x in a.split(',')if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in r;r[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in r;r[n]=[]
assert set(r)=={want} and Path(m+'.audit.lean').read_text().count('#check (@')==1
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':1,'axioms':r,'official_effect':'genuine positive-free original pzero supply; U2 complete only after actual official root integration'},indent=2)+'\n')
FINALFRONTENDAUDIT
then emit_final_frontend_candidate AXIOM-RECEIPT;exit 99;fi
dd="$W/returned-free-pzero-final";mkdir "$dd"
cp "$final.olean" "$final.lean" "$final.audit.lean" "$final-STRICT.log" "$final-INDEPENDENT-K.log" "$final-TYPE-AXIOMS.log" "$final-EXACT-TYPES-AXIOMS.json" CAPSULE-PIN.txt standard-facets.log EXACT-COMMON-GRID-ORIGINAL-DONOR-LOCATORS.json FINAL-EXACT-PHYSICAL-PARENTS-IMMUTABLE-RESTORE.json FINAL-ORIGINAL-EXACT-NAME-ELABORATION-PREFLIGHT.json "$dd/"
sha256sum "$m11.olean" "$selend.olean" > "$dd/EXACT-PHYSICAL-AND-GRID-PARENTS.txt"
(cd "$dd";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/final-frontend-sums";cp "$W/final-frontend-sums" SHA256SUMS
outname=H3-Actual-Original-Positive-Free-Unrounded-PZero-Same-Whole-R-Physical-Mark-GridSpan-Supplier-Exact-Types-And-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
