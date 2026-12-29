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
 cp "$m.olean" "$m.lean" "$m.audit.lean" "$m.types-axioms-names.json" "$m-STRICT.log" CAPSULE-PIN.txt POSITIVE-FREE-FIRST-SEVEN-ORIGINAL-SOURCE-ESCROW-AND-EXACT-PZERO-PARENT-PINS.json standard-facets.log REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-FIRST-STAGE-1.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGES-2-5.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-6.json REUSED-ACTUAL-ACCEPTED-POSITIVE-FREE-STAGE-7.json REUSED-ACTUAL-SELECTED-P1-STAGE8.json STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json STAGE8-OBSERVED-V128-EXACT-TWO-DEF-EQUALITY-R11.json "$d/"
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
embedded={'ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28.lean': 'aW1wb3J0IFRoZUdlbnVpbmVTYW1lUmF3RnVsbEZyZWVQcml2YXRlU291cmNlUGF5c0FsbEluaXRpYWxQcml2YXRlU2hhcmVkQW5kUG9zdFByaXZhdGVSYW5rQmlsbHNCZWZvcmVTcGVjdHJ1bURlYzI4CmltcG9ydCBBY3R1YWxBbnlGaW5pdGVGcmVlQW5kUHJpdmF0ZVJlY2VpdmVyT3duZXJDdXRzQXJlT25lT3JpZ2luYWxBbmNob3JBcnJheUFuZEFueU9wZW5Hb29kTmF0aXZlQ2hhcnRNZWV0c1RoZVdob2xlT3JpZ2luYWxTcGVjdHJhbFJvc3RlckRlYzI4CmltcG9ydCBTZWxlY3RlZEFjdHVhbENvbW1vblBvc2l0aXZlUHJpdmF0ZUJhbmtSb290c09uRXhhY3RGcmVlRmlyc3RTZXZlbkRlYzI5CgpuYW1lc3BhY2UgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAKb3BlbiBNYXRyaXggTXZQb2x5bm9taWFsIE1vZHVsZSBMaW5lYXJNYXAgU3VibW9kdWxlIFNldApvcGVuIHNjb3BlZCBCaWdPcGVyYXRvcnMgQ2xhc3NpY2FsCnNldF9vcHRpb24gYXV0b0ltcGxpY2l0IGZhbHNlCm5vbmNvbXB1dGFibGUgc2VjdGlvbgoKLy0tIEZ1bGwtd2lkdGggcG9zaXRpdmUtZnJlZSBjaGFydCBhbmQgYSBwb3NpdGl2ZSBwcml2YXRlIGNvdW50IHdpdGggYQpnZW51aW5lIGFkZGl0aW9uYWwgc2hhcmVkIHJlY2VpdmVyLiBUaGUgZW50aXJlIG9yaWdpbmFsIGxvY2FsIG93bmVyCnJvc3RlciBpcyBjaG9zZW4gb25jZSBmcm9tIHRoZSBhY3R1YWwgNjExMCBmcmVlIGdyYXBoOyB0aGVuIFJhZG8gY3V0cwphbGwgcHJpdmF0ZSByb3dzIGFuZCB0aGUgb25lIHJlYWwgYWRkaXRpb25hbCByZWNlaXZlciB0b2dldGhlciB3aXRoCnRoZSBleGFjdCBVJyByYW5rIGFuZCB0aGUgc3Vydml2aW5nICgxNCkuIEFsbCBvZiB0aG9zZSBzYW1lIGNob3NlbgpwbGFuZXMgYmVjb21lIHRoZSBvbmUgdHJ1ZSBhbmNob3IvZnJlZSByYXcgdGFibGUuIEluIHBhcnRpY3VsYXIgdGhpcwppcyBub3QgYSBzdXBwbHktb3JhY2xlIGh5cG90aGVzaXMgaW4gdGhlIGZpbmFsIGJlZm9yZS1zcGVjdHJ1bSByYW5rCndpdG5lc3MsIGFuZCBkb2VzIG5vdCByZXF1aXJlIGFuIG9sZCBuYXRpdmUgbm9ucGF5bWVudCBndWFyZC4gLS8KdGhlb3JlbSBhY3R1YWxfZnJlZV9uYXRpdmVfcG9zaXRpdmVfcHJpdmF0ZV9wcmVsYW5kX2hhc190aGVfdHJ1ZV9vcmlnaW5hbF9hbGxfYW5kX3N0YWNrZWRfcmFua190ZXN0c19vbl9vbmVfcmF3X2Zvcl9lYWNoX2pvaW50X29yaWdpbmFsX3Jvc3Rlcl9kZWMyOAogICAge0IgdSBmIEUgZCBtIHAgczrihJV9KGhlOkU9MiooQisxKStmKShkaW06Qj1kK3UpCiAgICAob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKGRwOjLiiaRkKSh1cDoy4omkdSkobWFzczpFPW0qZCtzKShwb3M6MDxzKShzZDpzPGQpKGZpbGw6c+KJpG0pCiAgICAoYWZmb3JkOnAqc+KJpGQtcykoZml0OmQtcy1wKnPiiaRtLXMrMSk6CiAgICDiiIN2OkZpbiAoQisxKeKGkuKEgixGdW5jdGlvbi5JbmplY3RpdmUgdiDiiKcgRnVuY3Rpb24uSW5qZWN0aXZlIChmdW4gaT0+diBpXjIpIOKIpwogICAgICDiiIBsYWI6KEZpbiAobSsxKeKKlShGaW4gKHArMSnDl0ZpbiBtKSnihqpGaW4gKEIrMSksCiAgICAgIOKIg3JhdzpVMkN1dFJhdzEzMTQgQiB1IGbihpLihIIsCiAgICAgICAgbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpCiAgICAgICAgIChmdW4gaT0+bGFiICguaW5sIGkpKSAoZnVuIGggaT0+bGFiICguaW5yIChoLmNhc3RTdWNjLGkpKSkgKGZ1biBpPT5sYWIgKC5pbnIgKEZpbi5sYXN0IHAsaSkpKSB2IChkLXMtcCpzKSByYXc6PWJ5CiAgY2xhc3NpY2FsCiAgb2J0YWluIOKfqHYsZnJlZSxodixodjIsdyxpbnNpZGUsbGl2ZeKfqTo9YWN0dWFsX2Z1bGxfd2lkdGhfZnJlZV9iYW5rX2JlZm9yZV9hbnlfcHplcm9fcm9zdGVyX293bnNfdGhlX3NhbWVfYWxsX29yaWdpbmFsX293bmVyX3Nsb3RzX2RlYzI4IGhlIG9yZAogIGhhdmUgbGl2ZSc64oiAbixu4omkZmlucmFuayDihIIgKEZpbiBF4oaS4oSCKeKGkuKIgGU6RmluIG7ihqpGaW4gKEIrMSnDl0ZpbiBCLExpbmVhckluZGVwZW5kZW50IOKEgiAod+KImGUpOj1ieQogICAgaW50cm8gbiBib3VuZCBlCiAgICBhcHBseSBsaXZlIG4gXyBlCiAgICBzaW1wYSBvbmx5IFtNb2R1bGUuZmlucmFua19waSxGaW50eXBlLmNhcmRfZmluXSB1c2luZyBib3VuZAogIHJlZmluZSDin6h2LGh2LGh2Miw/X+KfqQogIGludHJvIGxhYgogIGxldCBzbmQgKGk6RmluIChtKzEpKTo9bGFiICguaW5sIGkpCiAgbGV0IHBycyAoaDpGaW4gcCkgKGo6RmluIG0pOj1sYWIgKC5pbnIgKGguY2FzdFN1Y2MsaikpCiAgbGV0IGV4dHJhIChqOkZpbiBtKTo9bGFiICguaW5yIChGaW4ubGFzdCBwLGopKQogIGxldCBvd246RmluIChtKzEp4oaqRmluIChCKzEpOj3in6hzbmQsZnVuIF8gXyBoPT5TdW0uaW5sLmluaiAobGFiLmluamVjdGl2ZSBoKeKfqQogIGhhdmUgZGg6ZOKJpEI6PWJ5IG9tZWdhCiAgbGV0IGZpcnN0OkZpbiAobSsxKTo9KEZpbi5sYXN0IG0pLnN1Y2NBYm92ZSAoKEZpbi5jYXN0TEVFbWIgKHNob3cgMeKJpG0gYnkgb21lZ2EpKSAoMDpGaW4gMSkpCiAgaGF2ZSBmaXJzdDA6Zmlyc3Q9MDo9YWN0dWFsRnJlZU5hdGl2ZURlc2lnbmF0ZWRPcmlnaW5hbEZpcnN0U2VuZGVyRnJvbURlbGV0aW5nVGhlTGFzdExhYmVsSXNaZXJvRGVjMjggKGJ5IG9tZWdhKQogIGxldCBBIChpOkZpbiAobSsxKSkgKGo6RmluIGQpOkZpbiBF4oaS4oSCOj13IChzbmQgaSxGaW4uY2FzdExFRW1iIGRoIGopCiAgbGV0IFU6U3VibW9kdWxlIOKEgiAoRmluIChtKzEp4oaSRmluIEXihpLihIIpOj0KICAgIFN1Ym1vZHVsZS5waSBTZXQudW5pdiAoZnVuIGk9PnNwYW4g4oSCIChTZXQucmFuZ2UgKEEgaSkpKeKKkwogICAgICAo4oiRaTpGaW4gKG0rMSksKExpbmVhck1hcC5wcm9qIGk6KEZpbiAobSsxKeKGkkZpbiBF4oaS4oSCKeKGkuKCl1vihIJdKEZpbiBF4oaS4oSCKSkpLmtlcgogIG9idGFpbiDin6h6LG1kLFUnLGVxVSxkaW1VLHBheeKfqTo9CiAgICBSZWN0YW5ndWxhckgzLkdhbGUuR2VudWluZURlZGljYXRlZE9yaWdpbmFsUmFkb0RlYzI4LmJvdGhfYWNjZXB0ZWRfZnVsbHNwYXJrX3ByZWxhbmRfY2hhcnRzX29ubHlfbmVlZF90aGVfYWN0dWFsX3BhcGVyX2FyaXRobWV0aWNfdG9fcGF5X2FsbF9wcml2YXRlX3Jvd3NfYW5kX3RoZV90cnVlX3NoYXJlZF9mb3VydGVlbl9kZWMyOAogICAgICBkaW0gZHAgdXAgbWFzcyBwb3Mgc2QgZmlsbCBhZmZvcmQgZml0IGxhYiB3IGxpdmUnCiAgbGV0IEMgKHk6RmluIChwKzEpKSAocTpGaW4gbcOXRmluIGQpOkZpbiBF4oaS4oSCOj3iiJFqOkZpbiBCLHogeSAocSxqKSDigKIgdyAobGFiICguaW5yICh5LHEuMSkpLGopCiAgbGV0IEsgKGk6RmluIChtKzEp4oqVKEZpbiAocCsxKcOXRmluIG0pKTpTdWJtb2R1bGUg4oSCIChGaW4gReKGkuKEgik6PQogICAgc3BhbiDihIIgKFNldC5yYW5nZSAoU3VtLmVsaW0gQSAoZnVuIHEgaj0+QyBxLjEgKHEuMixqKSkgaSkpCiAgaGF2ZSBtZW1TIChpOkZpbiAobSsxKSk6SyAoLmlubCBpKeKJpChuYXRpdmVGcmVlRnVsbFdpZHRoT3duZXJSZWFkRGVjMjggb3JkIHYgZnJlZSAobGFiICguaW5sIGkpKSkucmFuZ2U6PWJ5CiAgICBhcHBseSBzcGFuX2xlLm1wcgogICAgcmludHJvIF8g4p+oaixyZmzin6kKICAgIGV4YWN0IGluc2lkZSAobGFiICguaW5sIGkpLEZpbi5jYXN0TEVFbWIgZGggaikKICBoYXZlIG1lbVIgKHk6RmluIChwKzEpKSAoaTpGaW4gbSk6SyAoLmluciAoeSxpKSniiaQobmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiAoLmluciAoeSxpKSkpKS5yYW5nZTo9YnkKICAgIGFwcGx5IHNwYW5fbGUubXByCiAgICByaW50cm8gXyDin6hqLHJmbOKfqQogICAgbGV0IEQ6U3VibW9kdWxlIOKEgiAoRmluIEXihpLihIIpOj0obmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiAoLmluciAoeSxpKSkpKS5yYW5nZQogICAgY2hhbmdlICjiiJFrOkZpbiBCLHogeSAoKGksaiksaykg4oCiIHcgKGxhYiAoLmluciAoeSxpKSksaykp4oiIRAogICAgZXhhY3QgU3VibW9kdWxlLnN1bV9tZW0gRCAoZnVuIGsgXz0+RC5zbXVsX21lbSAoeiB5ICgoaSxqKSxrKSkgKGluc2lkZSAobGFiICguaW5yICh5LGkpKSxrKSkpCiAgaGF2ZSBzdWIgKGk6RmluIChtKzEp4oqVKEZpbiAocCsxKcOXRmluIG0pKTpLIGniiaQobmF0aXZlRnJlZUZ1bGxXaWR0aE93bmVyUmVhZERlYzI4IG9yZCB2IGZyZWUgKGxhYiBpKSkucmFuZ2U6PWJ5CiAgICByY2FzZXMgaSB3aXRoIGF84p+oeSxp4p+pCiAgICDCtyBleGFjdCBtZW1TIGEKICAgIMK3IGV4YWN0IG1lbVIgeSBpCiAgaGF2ZSBkaW1zUyAoaTpGaW4gKG0rMSkpOmZpbnJhbmsg4oSCIChLICguaW5sIGkpKT1kOj1ieQogICAgbGV0IGU6RmluIGTihqpGaW4gKEIrMSnDl0ZpbiBCOj3in6hmdW4gaj0+KHNuZCBpLEZpbi5jYXN0TEVFbWIgZGggaiksZnVuIF8gXyBoPT4oRmluLmNhc3RMRUVtYiBkaCkuaW5qZWN0aXZlIChjb25nckFyZyBQcm9kLnNuZCBoKeKfqQogICAgaGF2ZSBpbmQ6TGluZWFySW5kZXBlbmRlbnQg4oSCIChBIGkpOj1saXZlIGQgKGJ5IG9tZWdhKSBlCiAgICBjaGFuZ2UgZmlucmFuayDihIIg4oaRKHNwYW4g4oSCIChTZXQucmFuZ2UgKEEgaSkpKT1kCiAgICBzaW1wYSBvbmx5IFtGaW50eXBlLmNhcmRfZmluXSB1c2luZyBmaW5yYW5rX3NwYW5fZXFfY2FyZCBpbmQKICBoYXZlIGRpbXNSICh5OkZpbiAocCsxKSkgKGk6RmluIG0pOmZpbnJhbmsg4oSCIChLICguaW5yICh5LGkpKSk9ZDo9YnkKICAgIGhhdmUgaW5kOkxpbmVhckluZGVwZW5kZW50IOKEgiAoQyB5KTo9bGluZWFySW5kZXBlbmRlbnRfaWZmX2NhcmRfZXFfZmlucmFua19zcGFuLm1wcgogICAgICAoYnkgc2ltcGEgb25seSBbRmludHlwZS5jYXJkX3Byb2QsRmludHlwZS5jYXJkX2ZpbixTZXQuZmlucmFua10gdXNpbmcgKG1kIHkpLnN5bW0pCiAgICBoYXZlIGxpOkxpbmVhckluZGVwZW5kZW50IOKEgiAoZnVuIGo6RmluIGQ9PkMgeSAoaSxqKSk6PWluZC5jb21wIChmdW4gaj0+KGksaikpIChmdW4gXyBfIGg9PmNvbmdyQXJnIFByb2Quc25kIGgpCiAgICBjaGFuZ2UgZmlucmFuayDihIIg4oaRKHNwYW4g4oSCIChTZXQucmFuZ2UgKGZ1biBqOkZpbiBkPT5DIHkgKGksaikpKSk9ZAogICAgc2ltcGEgb25seSBbRmludHlwZS5jYXJkX2Zpbl0gdXNpbmcgZmlucmFua19zcGFuX2VxX2NhcmQgbGkKICBoYXZlIGRpbXMgKGk6RmluIChtKzEp4oqVKEZpbiAocCsxKcOXRmluIG0pKTpmaW5yYW5rIOKEgiAoSyBpKT1kOj1ieQogICAgcmNhc2VzIGkgd2l0aCBhfOKfqHksaeKfqQogICAgwrcgZXhhY3QgZGltc1MgYQogICAgwrcgZXhhY3QgZGltc1IgeSBpCiAgb2J0YWluIOKfqHJhdyxfLG9udG8sc2FtZeKfqTo9bmF0aXZlRnJlZUFsbEFjdHVhbENob3NlblByaXZhdGVBbmRTaGFyZWRPd25lckN1dHNIYXZlT25lT3JpZ2luYWxSYXdBbmRFeGFjdGx5VGhlaXJQaHlzaWNhbFBvbGFyRGVjMjgKICAgICAgZGltIG9yZCB2IGZyZWUgbGFiIEsgc3ViIGRpbXMKICByZWZpbmUg4p+ocmF3LD9f4p+pCiAgaGF2ZSBzZW5kRXE6Rmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gKG0rMSk9Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoc25kIGkpKT0KICAgICAgc3BhbiDihIIgKFNldC5yYW5nZSAoZnVuIHE6RmluIChtKzEpw5dGaW4gZD0+QSBxLjEgcS4yKSk6PWJ5CiAgICBjaGFuZ2UgRmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gKG0rMSk9Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAobGFiICguaW5sIGkpKSk9XwogICAgc2ltcF9ydyBbc2FtZV0KICAgIGV4YWN0IG9yaWdpbmFsRnVsbEZpblJvc3RlclN1cEV4YWN0bHlUaGVBY2NlcHRlZEluZGV4ZWRSZWN0YW5nbGVTcGFuRGVjMjggQQogIGhhdmUgcmVjdkVxICh5OkZpbiAocCsxKSk6Rmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChsYWIgKC5pbnIgKHksaSkpKSk9CiAgICAgIHNwYW4g4oSCIChTZXQucmFuZ2UgKEMgeSkpOj1ieQogICAgc2ltcF9ydyBbc2FtZV0KICAgIGV4YWN0IG9yaWdpbmFsRnVsbEZpblJvc3RlclN1cEV4YWN0bHlUaGVBY2NlcHRlZEluZGV4ZWRSZWN0YW5nbGVTcGFuRGVjMjggKGZ1biBpIGo9PkMgeSAoaSxqKSkKICBsZXQgRDpNYXRyaXggKEZpbiBFKSAoRmluIChtKzEpw5dGaW4gZCkg4oSCOj1mdW4gZSBxPT5BIHEuMSBxLjIgZQogIGhhdmUgc3I6RC5yYW5rPUXiiKdmaW5yYW5rIOKEgiBELm11bFZlY0xpbi5rZXI9ZC1zOj0KICAgIFJlY3Rhbmd1bGFySDMuR2FsZS5GdWxsT3JpZ2luYWxTZXBhcmF0ZVJvd3NEZWMyOC51Ml90aGVfdHJ1ZV9rZXJuZWxfb3Zlcl9hbl9hY3R1YWxfYmVmb3JlX21hcmtzX2Z1bGxzcGFya19zZW5kZXJfY2hhcnRfaGFzX3RoZV91bnJvdW5kZWRfbmF0aXZlX3RfZGltZW5zaW9uX2RlYzI3IG1hc3Mgc2QubGUgZGggb3duIHcgbGl2ZQogIGhhdmUgcmFua1NlbmQ6ZmlucmFuayDihIIg4oaRKEZpbnNldC51bml2LnN1cCAoZnVuIGk6RmluIChtKzEpPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHNuZCBpKSkpPUU6PWJ5CiAgICBoYXZlIGg6PXNyLjEKICAgIHJ3IFtNYXRyaXgucmFua19lcV9maW5yYW5rX3NwYW5fY29sc10gYXQgaAogICAgY2hhbmdlIGZpbnJhbmsg4oSCIChzcGFuIOKEgiAoU2V0LnJhbmdlIChmdW4gcTpGaW4gKG0rMSnDl0ZpbiBkPT5BIHEuMSBxLjIpKSk9RSBhdCBoCiAgICBydyBbc2VuZEVxXQogICAgZXhhY3QgaAogIGhhdmUgZnVsbDpGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiAobSsxKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChzbmQgaSkpPeKKpDo9YnkKICAgIGFwcGx5IFN1Ym1vZHVsZS5lcV9vZl9sZV9vZl9maW5yYW5rX2xlIGxlX3RvcAogICAgcncgW2ZpbnJhbmtfdG9wLE1vZHVsZS5maW5yYW5rX3BpLEZpbnR5cGUuY2FyZF9maW4scmFua1NlbmRdCiAgaGF2ZSBwUmFuayAoaDpGaW4gcCk6ZmlucmFuayDihIIg4oaRKEZpbnNldC51bml2LnN1cCAoZnVuIGk6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaSkpKT1tKmQ6PWJ5CiAgICBydyBbc2hvdyAoRmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChwcnMgaCBpKSkpPQogICAgICAgIHNwYW4g4oSCIChTZXQucmFuZ2UgKEMgaC5jYXN0U3VjYykpIGZyb20gcmVjdkVxIGguY2FzdFN1Y2NdCiAgICBleGFjdCBtZCBoLmNhc3RTdWNjCiAgaGF2ZSBlUmFuazpmaW5yYW5rIOKEgiDihpEoRmluc2V0LnVuaXYuc3VwIChmdW4gaTpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChleHRyYSBpKSkpPW0qZDo9YnkKICAgIHJ3IFtzaG93IChGaW5zZXQudW5pdi5zdXAgKGZ1biBpOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGV4dHJhIGkpKSk9CiAgICAgICAgc3BhbiDihIIgKFNldC5yYW5nZSAoQyAoRmluLmxhc3QgcCkpKSBmcm9tIHJlY3ZFcSAoRmluLmxhc3QgcCldCiAgICBleGFjdCBtZCAoRmluLmxhc3QgcCkKICBoYXZlIG9yaWdpbmFsIChNOkZpbiAobSsxKeKGkkZpbiBF4oaS4oSCKTpN4oiIVSfihpRN4oiIVeKIp+KIgGg6RmluIHAsTSBmaXJzdOKIiHNwYW4g4oSCIChTZXQucmFuZ2UgKEMgaC5jYXN0U3VjYykpOj1lcVUgTQogIGhhdmUgdHJ1ZVUgKE06RmluIChtKzEp4oaSRmluIEXihpLihIIpOk3iiIhVJ+KGlAogICAgICAo4oiAaSxNIGniiIhuYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHNuZCBpKSniiKco4oiRaSxNIGkpPTDiiKcKICAgICAg4oiAaDpGaW4gcCxNIDDiiIhGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHBycyBoIGopKTo9YnkKICAgIHJ3IFtvcmlnaW5hbCBNXQogICAgY29uc3RydWN0b3IKICAgIMK3IHJpbnRybyDin6htdSxwcuKfqQogICAgICByZWZpbmUg4p+oP18sP18sP1/in6kKICAgICAgwrcgaW50cm8gaQogICAgICAgIGhhdmUgaDo9U3VibW9kdWxlLm1lbV9waS5tcCBtdS4xIGkgKFNldC5tZW1fdW5pdiBpKQogICAgICAgIGNoYW5nZSBNIGniiIhuYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGxhYiAoLmlubCBpKSkKICAgICAgICBydyBbc2FtZV0KICAgICAgICBleGFjdCBoCiAgICAgIMK3IHNpbXBhIG9ubHkgW0xpbmVhck1hcC5zdW1fYXBwbHksTGluZWFyTWFwLnByb2pfYXBwbHldIHVzaW5nIExpbmVhck1hcC5tZW1fa2VyLm1wIG11LjIKICAgICAgwrcgaW50cm8gaAogICAgICAgIGNoYW5nZSBNIDDiiIhGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGxhYiAoLmluciAoaC5jYXN0U3VjYyxqKSkpKQogICAgICAgIHJ3IFtyZWN2RXEgaC5jYXN0U3VjYyzihpBmaXJzdDBdCiAgICAgICAgZXhhY3QgcHIgaAogICAgwrcgcmludHJvIOKfqGVhY2gsemVybyxwcuKfqQogICAgICByZWZpbmUg4p+o4p+oP18sP1/in6ksP1/in6kKICAgICAgwrcgYXBwbHkgU3VibW9kdWxlLm1lbV9waS5tcHIKICAgICAgICBpbnRybyBpIF8KICAgICAgICBoYXZlIGg6PWVhY2ggaQogICAgICAgIGNoYW5nZSBNIGniiIhuYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGxhYiAoLmlubCBpKSkgYXQgaAogICAgICAgIHJ3IFtzYW1lXSBhdCBoCiAgICAgICAgZXhhY3QgaAogICAgICDCtyBhcHBseSBMaW5lYXJNYXAubWVtX2tlci5tcHIKICAgICAgICBzaW1wYSBvbmx5IFtMaW5lYXJNYXAuc3VtX2FwcGx5LExpbmVhck1hcC5wcm9qX2FwcGx5XSB1c2luZyB6ZXJvCiAgICAgIMK3IGludHJvIGgKICAgICAgICBoYXZlIHg6PXByIGgKICAgICAgICBjaGFuZ2UgTSAw4oiIRmluc2V0LnVuaXYuc3VwIChmdW4gajpGaW4gbT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChsYWIgKC5pbnIgKGguY2FzdFN1Y2MsaikpKSkgYXQgeAogICAgICAgIHJ3IFtyZWN2RXEgaC5jYXN0U3VjYyzihpBmaXJzdDBdIGF0IHgKICAgICAgICBleGFjdCB4CiAgaGF2ZSB0cnVlUGF5IChNOkZpbiAobSsxKeKGkkZpbiBF4oaS4oSCKSAobW06TeKIiFUnKShuejpN4omgMCk6c3BhbiDihIIgKFNldC5yYW5nZSBNKeKKlAogICAgICBGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGV4dHJhIGopKT3iiqQ6PWJ5CiAgICBydyBbc2hvdyBGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGV4dHJhIGopKT0KICAgICAgIHNwYW4g4oSCIChTZXQucmFuZ2UgKEMgKEZpbi5sYXN0IHApKSkgZnJvbSByZWN2RXEgKEZpbi5sYXN0IHApXQogICAgZXhhY3QgcGF5IE0gbW0gbnoKICBleGFjdCBuYXRpdmVGcmVlQWN0dWFsUG9zaXRpdmVQcml2YXRlUmFua0dvb2RGcm9tVGhlT3JpZ2luYWxTYW1lUmF3Q2hvc2VuT3duZXJBbmRSZXN0cmljdGVkU2VuZGVyUGF5bWVudERlYzI4CiAgICBkaW0gb3JkIHNuZCBwcnMgZXh0cmEgdiByYXcgKGZ1biBpPT5vbnRvICguaW5sIGkpKSAoZnVuIGggaj0+b250byAoLmluciAoaC5jYXN0U3VjYyxqKSkpCiAgICAoZnVuIGo9Pm9udG8gKC5pbnIgKEZpbi5sYXN0IHAsaikpKSBmdWxsIHBSYW5rIGVSYW5rIFUnIHRydWVVIGRpbVUgdHJ1ZVBheQoKZW5kCmVuZCBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsNjExMAo=', 'ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28.audit.lean': 'aW1wb3J0IEFjdHVhbEZ1bGxXaWR0aEZyZWVOYXRpdmVQb3NpdGl2ZVByaXZhdGVCZWZvcmVTcGVjdHJ1bVJhbmtXaXRuZXNzQXRFdmVyeU9yaWdpbmFsSm9pbnRSb3N0ZXJGcm9tVGhlVHJ1ZVBhcGVySW50ZWdlclBheW1lbnRzRGVjMjgKbmFtZXNwYWNlIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCm9wZW4gTWF0cml4IE12UG9seW5vbWlhbCBNb2R1bGUgTGluZWFyTWFwIFN1Ym1vZHVsZSBTZXQKb3BlbiBzY29wZWQgQmlnT3BlcmF0b3JzIENsYXNzaWNhbApzZXRfb3B0aW9uIGF1dG9JbXBsaWNpdCBmYWxzZQpub25jb21wdXRhYmxlIHNlY3Rpb24KZXhhbXBsZQogICAge0IgdSBmIEUgZCBtIHAgczrihJV9KGhlOkU9MiooQisxKStmKShkaW06Qj1kK3UpCiAgICAob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKGRwOjLiiaRkKSh1cDoy4omkdSkobWFzczpFPW0qZCtzKShwb3M6MDxzKShzZDpzPGQpKGZpbGw6c+KJpG0pCiAgICAoYWZmb3JkOnAqc+KJpGQtcykoZml0OmQtcy1wKnPiiaRtLXMrMSk6CiAgICDiiIN2OkZpbiAoQisxKeKGkuKEgixGdW5jdGlvbi5JbmplY3RpdmUgdiDiiKcgRnVuY3Rpb24uSW5qZWN0aXZlIChmdW4gaT0+diBpXjIpIOKIpwogICAgICDiiIBsYWI6KEZpbiAobSsxKeKKlShGaW4gKHArMSnDl0ZpbiBtKSnihqpGaW4gKEIrMSksCiAgICAgIOKIg3JhdzpVMkN1dFJhdzEzMTQgQiB1IGbihpLihIIsCiAgICAgICAgbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZVVucm91bmRlZFJhbmtHb29kRGVjMjggKEU6PUUpCiAgICAgICAgIChmdW4gaT0+bGFiICguaW5sIGkpKSAoZnVuIGggaT0+bGFiICguaW5yIChoLmNhc3RTdWNjLGkpKSkgKGZ1biBpPT5sYWIgKC5pbnIgKEZpbi5sYXN0IHAsaSkpKSB2IChkLXMtcCpzKSByYXc6PWFjdHVhbF9mcmVlX25hdGl2ZV9wb3NpdGl2ZV9wcml2YXRlX3ByZWxhbmRfaGFzX3RoZV90cnVlX29yaWdpbmFsX2FsbF9hbmRfc3RhY2tlZF9yYW5rX3Rlc3RzX29uX29uZV9yYXdfZm9yX2VhY2hfam9pbnRfb3JpZ2luYWxfcm9zdGVyX2RlYzI4IGhlIGRpbSBvcmQgZHAgdXAgbWFzcyBwb3Mgc2QgZmlsbCBhZmZvcmQgZml0CiNwcmludCBheGlvbXMgYWN0dWFsX2ZyZWVfbmF0aXZlX3Bvc2l0aXZlX3ByaXZhdGVfcHJlbGFuZF9oYXNfdGhlX3RydWVfb3JpZ2luYWxfYWxsX2FuZF9zdGFja2VkX3JhbmtfdGVzdHNfb25fb25lX3Jhd19mb3JfZWFjaF9qb2ludF9vcmlnaW5hbF9yb3N0ZXJfZGVjMjgKZW5kCmVuZCBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsNjExMAo=', 'STAGE8-SOURCE-ONLY-EXACT-IMPORT-CHANGE.json': 'ewogICJzdGF0dXMiOiAic291cmNlLW9ubHk7IHdhaXQgZm9yIHNldmVuIGFjdHVhbCBmaXJzdC1mcmVlIHByb29mcyBhbmQgZnVsbCBzaGFyZWQgUDEgZG9ub3IgcmVzdG9yZSwgbmV2ZXIgY2xhaW0gYSBuZXcgdGhlb3JlbSB1bnRpbCBvcmRpbmFyeSBzdHJpY3QvZXhhY3QgdHlwZWQvMyBheGlvbXMvaW5kZXBlbmRlbnQgSyIsCiAgInN0YWdlOF9zdGVtIjogIkFjdHVhbEZ1bGxXaWR0aEZyZWVOYXRpdmVQb3NpdGl2ZVByaXZhdGVCZWZvcmVTcGVjdHJ1bVJhbmtXaXRuZXNzQXRFdmVyeU9yaWdpbmFsSm9pbnRSb3N0ZXJGcm9tVGhlVHJ1ZVBhcGVySW50ZWdlclBheW1lbnRzRGVjMjgiLAogICJvcmlnaW5hbF9zdGFnZThfc291cmNlX3NoYSI6ICIxOTkzYjRhNmVkY2U0NWUyNmM4ZTM2ZWRmZGVmMGM1YzdhMDVlMTQ1NGM2OGM4MWNkYTM4ZjhjNWNkNjdkNzk3IiwKICAic3RhZ2U4X2ltcG9ydF9vbmx5X3JldmlzaW9uX3NoYSI6ICI5Yzk5ZDI4YTdhOTJjMmMyNmZhZTRkZmU5YzNlYzE1Mjc5Y2M5N2NhNDYzYmUxZTlhODFiM2VhMDU2MDAxNGRjIiwKICAic3RhZ2U4X2F1ZGl0X29yaWdpbmFsX3NoYSI6ICJkNGQ4MjU4ZDAwZjJhYzcxYThkYzlhOWYzZmY0M2UyMTJhZTc2YmYwYWQ1ZTQ4NDM0MDk1MzJhNGQ4YzM4OWQxIiwKICAic2VsZWN0ZWRfYWN0dWFsX3RocmVlX3RoZW9yZW1fdHlwZV9hdWRpdF9zb3VyY2Vfc2hhIjogIjUwNjg2YzYwNGQ5OTQyYTdmMGY1MGE5NDhiNDlkZDE0ZGM2ZGQxNDk4ODNiM2UwYzhkMWU2MmVlODk2YThkMmIiLAogICJzZWxlY3RlZF9ib2R5X2ltcG9ydF9vbmx5X3JldmlzaW9uX3NoYSI6ICIzNmFiNjI1NmE0ZWVhNDA3ZWQyZTM5YmRmYWQxZDllYjY0NjQ4Nzc4ZDU1NWQ3ZmE4MDI4OTkzZjE1NjQxMDVkIiwKICAiYWN0dWFsX1AxUjZfdGVybWluYWxfcmF3X3NoYSI6ICIxODBlNGRlNTczZTFmYzg4OGY4N2NkOTY1YWViYTUyNDQwYTA0MDFmOGZhNjY3YWEyMjVjNmQ3ODg4OTc3OGI3IiwKICAiYWN0dWFsX1AxUjZfYXJjaGl2ZV9zaGEiOiAiNzAyZjYwNWUyYmVlZDNjOWE5YmJlODBkNGU1ZDk4YmViMDk5Y2RmZDNmYWY1ZGE0OThhN2M0MjdlMDhkN2QwMyIsCiAgImFjdHVhbF9QMVI2X2pvYiI6IDE2MTg4MDU1NTI4NywKICAiZmlyc3Q3X3NvdXJjZV9zaGEiOiAiMzUwNzY1ODYwMjlhNmQyN2FhNWI3MTZkYTRiNWRjZTI2YWU5MzBiMjJiMmI5MjZlYWI0MDg0MWYyYjQzOWZjZCIsCiAgIm5ld19zY29wZV9lZmZlY3QiOiAibm9uZTsgc3RhZ2U4IHRydWUgcGh5c2ljYWwgYmVmb3JlLXNwZWN0cnVtIHdpdG5lc3Mgb25seSIKfQo=', 'STAGE8-OBSERVED-LEXER-AND-SUBMODULE-COERCIONS-ONLY-R9.json': 'ewogICJvbGRfc291cmNlX3NoYTI1NiI6ICI5Yzk5ZDI4YTdhOTJjMmMyNmZhZTRkZmU5YzNlYzE1Mjc5Y2M5N2NhNDYzYmUxZTlhODFiM2VhMDU2MDAxNGRjIiwKICAibmV3X3NvdXJjZV9zaGEyNTYiOiAiZTJjYjY3NWEyZGQzOTM2N2VhNTBiY2U4OTU0YWI0MWJhNGQyYzhlZmVhYjU0YzE3YzQ4MzQ3MjE2ZTA1ZGFkZCIsCiAgInVuY2hhbmdlZF9hdWRpdF9zaGEyNTYiOiAiZDRkODI1OGQwMGYyYWM3MWE4ZGM5YTlmM2ZmNDNlMjEyYWU3NmJmMGFkNWU0ODQzNDA5NTMyYTRkOGMzODlkMSIsCiAgInNvdXJjZV9vbmx5X29ic2VydmVkX3YxMjJfZmFpbHVyZSI6ICJsaW5lNTEgdW5leHBlY3RlZCBDKCB0aGVuIHJlbWFpbmluZyBzeW50YXggY2FzY2FkZTsgdXNlIGV4YWN0IGFscmVhZHkgb2JzZXJ2ZWQgbGV4aWNhbCBzcGFjaW5nIGFuZCBleHBsaWNpdCBTdWJtb2R1bGUgY29lcmNpb25zIGZyb20gYWNjZXB0ZWQgc3RhZ2U3IG9ubHkiLAogICJ3aGl0ZXNwYWNlX25hbWVzIjogMTcsCiAgIndoaXRlc3BhY2VfZm9sbG93aW5nX2JpbmRlcnMiOiA2LAogICJleHBsaWNpdF9zdWJtb2R1bGVfcmFua19jb2VyY2lvbnMiOiAzLAogICJub19zdGF0ZW1lbnRfb3JfcHJvb2ZfbG9naWNfY2hhbmdlIjogdHJ1ZSwKICAicHJpb3JfYWNjZXB0ZWRfc2V2ZW5fcmVwbGF5IjogZmFsc2UsCiAgImFjdHVhbF9hY2NlcHRlZF9zZWxlY3Rvcl9yZXBsYXkiOiBmYWxzZQp9Cg==', 'STAGE8-OBSERVED-V128-EXACT-TWO-DEF-EQUALITY-R11.json': 'ewogICJwcmlvcl9leGFjdF9SOV9zb3VyY2Vfc2hhMjU2IjogImUyY2I2NzVhMmRkMzkzNjdlYTUwYmNlODk1NGFiNDFiYTRkMmM4ZWZlYWI1NGMxN2M0ODM0NzIxNmUwNWRhZGQiLAogICJuZXdfc291cmNlX3NoYTI1NiI6ICJlYWUwZjUxOGEwYjM4ZWY4ZTlkOGIxOTkxMWE2MzNlODY1ZDExODIxYzNjYTlkYWMxZWIxNTFhMWQ5YzY1NDc4IiwKICAidW5jaGFuZ2VkX2F1ZGl0X3NoYTI1NiI6ICJkNGQ4MjU4ZDAwZjJhYzcxYThkYzlhOWYzZmY0M2UyMTJhZTc2YmYwYWQ1ZTQ4NDM0MDk1MzJhNGQ4YzM4OWQxIiwKICAib2JzZXJ2ZWRfYWN0dWFsX2pvYiI6IDE2MTk1MzMyNTkwMSwKICAiZXhhY3RseV90d29fb2JzZXJ2ZWRfbGluZTcxXzc2X2RlZmVxX2NoYW5nZXMiOiAiSyAoU3VtLmlubCBpKSAvIEsgKFN1bS5pbnIgKHksaSkpIGFyZSB0aGUgb3JpZ2luYWwgZXhhY3Qgc3BhbiAoQSBpKSAvIChmdW4gaj0+QyB5IChpLGopKTsgY2hhbmdlIG9ubHkgdGFyZ2V0IHRvIHRoZSBkZWZpbml0aW9uYWxseSBzYW1lIHR5cGUgYmVmb3JlIGV4aXN0aW5nIGZpbnJhbmtfc3Bhbl9lcV9jYXJkIHByb29mIiwKICAibm9fcHJvb2ZfbG9naWNfb3Jfc3RhdGVtZW50X2NoYW5nZSI6IHRydWUKfQo='}
for n,b64 in embedded.items():(p1/n).write_bytes(base64.b64decode(b64,validate=True))
meta=json.loads((p1/'STAGE8-OBSERVED-V128-EXACT-TWO-DEF-EQUALITY-R11.json').read_text())
assert H((p1/('ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28'+'.lean')).read_bytes())==meta['new_source_sha256'] and H((p1/('ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28'+'.audit.lean')).read_bytes())==meta['unchanged_audit_sha256']
(R/'REUSED-ACTUAL-SELECTED-P1-STAGE8.json').write_text(json.dumps({'actual_v122_selector_original_pin':pin,'actual_type_std3_receipt':rec,'prior_selector_generation_or_independent_K_again':False,'only_new_proof':'Stage9 after separately restored actual v131 Stage8'},indent=2)+'\n')
print('REUSED_ACTUAL_V122_SELECTOR_RAW_NO_PREVIOUS_PROOF_REPLAY',pin['selected_raw_sha256'],flush=True)

P1_RESTORE_ACTUAL_ONLY

# R12: prior Stage8 is an actual received source/object/type/K receipt.
# Stage9 is the only new strict frontend; no old proof or selector replay.
python3 - "$W" <<'EXACT_V128_RESTORE_ONE_ACCEPTED_DEFINITION_ONLY'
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

pin={'git_commit': 'd0c8493aea02cb9531cfa725f0cb386b8dc00a43', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161953325901-H3-Actual-Selected-One-Previously-Checked-Original-Native-Postprivate-Payment-Definition-On-The-Exact-Free-Physical-Chain-Dec29.tar.xz.b64.txt', 'text_bytes': 24748, 'text_sha256': '78a48a90ed0142ed2d6e04de1d8a89be54b0777dc737207c8e488ce9b20cfa15', 'archive_bytes': 18560, 'archive_sha256': '6bd348884a4c1fa35348adf6a014c640ac29a6785d0482faf96b0371ce6e5228', 'original_actual_raw_bytes': 32560, 'original_actual_raw_sha256': '3197113476634fd9e7c9a753d7dd387349f490d6e08328683a316814e860d5bf', 'actual_job_id': 161953325901, 'library_file_id': 'libfile_fde3_f-e39ba8512a748191b53f12d897bb8c70_d793ecd50af08191a0a41d7e23b43661', 'original_raw_header_imports': ['SelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29'], 'actual_generator_source_sha256': '9e2eecadf8718bf794774ed0724a9619f1cee78ef47f665f059a8e67de61f228', 'actual_rfl_audit_sha256': '9febfb0c2772b54c5e8f8c42187c7aea9b8d7857369ef980a633e1805e0aa2f9'}
sel='SelectedOriginalNativePostprivateRosterPaymentDefinitionOnExactFreePhysicalStagesDec29'
b=get(pin['git_commit'],pin['path'])
assert len(b)==pin['text_bytes'] and H(b)==pin['text_sha256']
z=base64.b64decode(b''.join(b.split()),validate=True);assert len(z)==pin['archive_bytes'] and H(z)==pin['archive_sha256']
fs=unpack(z);assert len(fs)-1==17
raw=fs[sel+'.olean'];assert len(raw)==pin['original_actual_raw_bytes'] and H(raw)==pin['original_actual_raw_sha256']
assert H(fs['Select'+sel+'.lean'])==pin['actual_generator_source_sha256']
assert H(fs['Audit'+sel+'.lean'])==pin['actual_rfl_audit_sha256']
for tag in ['REPLAY','INDEPENDENT-K','TYPE-AXIOMS']:assert b'Exit status: 0' in fs[sel+'-'+tag+'.log']
assert b'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE 1' in fs[sel+'-REPLAY.log'] and b'ORIGINAL_REQUIRED 72 ADDED 1 EXACT_BASE_COMPARED 0' in fs[sel+'-REPLAY.log']
assert b'replaying '+sel.encode() in fs[sel+'-INDEPENDENT-K.log']
rec=json.loads(fs[sel+'-EXACT-TYPES-AXIOMS.json']);root='RectangularH3.Gale.ActualAllUnroundedDedicatedAndSharedBillsDec28.nativePostprivateRosterPaymentsDec28'
assert rec['selected_declarations']==1 and rec['exact_original_definition_body_example_rfl']==1 and rec['original_full_CI_unchanged_stock_doCheck'] is True and rec['old_accepted_proof_replayed'] is False
assert set(rec['axioms'])=={root} and set(rec['axioms'][root])=={'propext','Classical.choice','Quot.sound'}
assert len(fs[sel+'.olean.selected.tsv'].splitlines())==1 and fs[sel+'.olean.selected.tsv'].decode().strip().split('\t')[1]==root
Q=cap/'positive-stage9-exact-v125';Q.mkdir(exist_ok=False);R=w/'results'
assert H((R/'SelectedActualCommonPositivePrivateBankRootsOnExactFreeFirstSevenDec29.olean').read_bytes())=='4c0395454c24913f20c50ec91c09d72adf5ac7f7f1dc5551e0c5a52d3d72c81f'
assert not (R/(sel+'.olean')).exists()
(R/(sel+'.olean')).write_bytes(raw)
(R/'ACTUAL-V125-ORIGINAL-NATIVE-POSTPRIVATE-DEFINITION-PIN.json').write_bytes(fs['ACTUAL-V125-ORIGINAL-NATIVE-POSTPRIVATE-DEFINITION-PIN.json'])
(R/'REUSED-ACTUAL-V128-NATIVE-POSTPRIVATE-DEFINITION.json').write_text(json.dumps({'actual_v128_original_definition_selector_pin':pin,'actual_exact_receipt':rec,'old_original_def_selector_or_K_replay_again':False},indent=2)+'\n')
(Q/'actual-v128-exact-original-selector-receipts').mkdir()
for n,b in fs.items():(Q/'actual-v128-exact-original-selector-receipts'/n).write_bytes(b)
for n,b64 in {'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.lean': 'aW1wb3J0IEF0QW5BY3R1YWxGdWxsRnJlZVByaXZhdGVSYXdXaXRoQWxsUmFua1Rlc3RzRXZlcnlUcnVlQ3V0UmVjZWl2ZXJBbmRTdXJ2aXZpbmdQaHlzaWNhbFNlbmRlcklzUmVjb3ZlcmVkV2l0aE5vRXh0cmFHZW9tZXRyeURlYzI4CmltcG9ydCBTZWxlY3RlZE9yaWdpbmFsTmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50RGVmaW5pdGlvbk9uRXhhY3RGcmVlUGh5c2ljYWxTdGFnZXNEZWMyOQoKbmFtZXNwYWNlIFJlY3Rhbmd1bGFySDMuR2FsZS5BY3R1YWw2MTEwCm9wZW4gTWF0cml4IE12UG9seW5vbWlhbCBNb2R1bGUgTGluZWFyTWFwIFN1Ym1vZHVsZSBTZXQKb3BlbiBzY29wZWQgQmlnT3BlcmF0b3JzIENsYXNzaWNhbApzZXRfb3B0aW9uIGF1dG9JbXBsaWNpdCBmYWxzZQpub25jb21wdXRhYmxlIHNlY3Rpb24KCi8tLSBPbmNlIHRoZSBhY3R1YWwgcmF3IGhhcyB0aGUgdHJ1ZSByYW5rIGJpbGxzLCB0aGUgcGh5c2ljYWwgcGF5bWVudHMKcmVxdWlyZWQgYnkgdGhlIENPTU1PTiBwb3NpdGl2ZS1wcml2YXRlIG5hdGl2ZSBmaW5hbCBwcm9vZiBmb2xsb3cuCkV2ZXJ5IHRydWUgc3Vydml2b3IgaGFzIGEgd2hvbGUgbmF0aXZlIHN0YWNrIHByZWltYWdlLCBzbyBpdHMgZGltZW5zaW9uCmlzIGJvdW5kZWQgYnkgdGhhdCBleGFjdCBzdGFjaydzIGtlcm5lbCBhbmQgYWxsIHN1cnZpdmluZyBkaXJlY3Rpb25zCmdpdmUgdGhlIG9yaWdpbmFsIGxhc3Qvc2hhcmVkIGF1Z21lbnRhdGlvbi4gU2VuZGVyIGluaXRpYWwgcmFuayBhbmQKZXZlcnkgcHJpdmF0ZSByYW5rIGFyZSByZXRhaW5lZCBzZXBhcmF0ZWx5LiAtLwp0aGVvcmVtIG5hdGl2ZUZyZWVBY3R1YWxQb3NpdGl2ZVByaXZhdGVHb29kUmF3R2l2ZXNBbGxUcnVlUGh5c2ljYWxQYXltZW50c0FuZEV4YWN0T3duZXJEaW1lbnNpb25zRm9yVGhlQ29tbW9uQWxsUmFua01hcmtDb25zdW1lckRlYzI4CiAgICB7QiB1IGYgRSBkIG0gcCBzIGs64oSVfShkaW06Qj1kK3UpKG1hc3M6RT1tKmQrcykob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKHNuZDpGaW4gKG0rMSnihpJGaW4gKEIrMSkpKHByczpGaW4gcOKGkkZpbiBt4oaSRmluIChCKzEpKShleHRyYTpGaW4gbeKGkkZpbiAoQisxKSkKICAgICh2OkZpbiAoQisxKeKGkuKEgikocmF3OlUyQ3V0UmF3MTMxNCBCIHUgZuKGkuKEgikKICAgIChnb29kOm5hdGl2ZUZyZWVBY3R1YWxQb3NpdGl2ZVByaXZhdGVVbnJvdW5kZWRSYW5rR29vZERlYzI4IChFOj1FKSBzbmQgcHJzIGV4dHJhIHYgayByYXcpOgogICAgbGV0IEs6PWZ1biBpOkZpbiAobSsxKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChzbmQgaSkKICAgIGxldCBXOj1mdW4gKHk6VW5pdOKKlUZpbiBwKShqOkZpbiBtKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChTdW0uZWxpbSAoZnVuIF89PmV4dHJhIGopIChmdW4gaD0+cHJzIGggaikgeSkKICAgICjiiIBpLGZpbnJhbmsg4oSCIChLIGkpPWQp4oinKOKIgHkgaixmaW5yYW5rIOKEgiAoVyB5IGopPWQp4oinKOKohmksSyBpKT3iiqTiiKcKICAgIF9yb290Xy5SZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsQWxsVW5yb3VuZGVkRGVkaWNhdGVkQW5kU2hhcmVkQmlsbHNEZWMyOC5uYXRpdmVQb3N0cHJpdmF0ZVJvc3RlclBheW1lbnRzRGVjMjggKGQtcykgayBzIDAgSyBXOj1ieQogIGNsYXNzaWNhbAogIGludHJvIEsgVwogIGxldCBWOj1GaW4gReKGkuKEggogIGxldCBEICh5OlVuaXTiipVGaW4gcCk6U3VibW9kdWxlIOKEgiBWOj3iqIZqLFcgeSBqCiAgbGV0IEIwOlN1Ym1vZHVsZSDihIIgKEZpbiAobSsxKeKGklYpOj1TdWJtb2R1bGUucGkgU2V0LnVuaXYgS+KKkyjiiJFpOkZpbiAobSsxKSwoTGluZWFyTWFwLnByb2ogaTooRmluIChtKzEp4oaSVinihpLigpdb4oSCXVYpKS5rZXIKICBsZXQgWjo9QjDiipPiqIVoOkZpbiBwLChEICguaW5yIGgpKS5jb21hcCAoTGluZWFyTWFwLnByb2ogMCkKICBsZXQgVSc6PW5hdGl2ZUZyZWVBY3R1YWxUcnVlUmVzdHJpY3RlZFBoeXNpY2FsU2VuZGVyRGVjMjggb3JkIHNuZCBwcnMgdiByYXcKICBsZXQgVDo9KG5hdGl2ZUZyZWVBY3R1YWxBbGxQb3NpdGl2ZVByaXZhdGVTdGFja1BvbHlub21pYWxEZWMyOCAodTo9dSkgKGY6PWYpIHNuZCBwcnMgdikubWFwIChldmFsIHJhdykKICBsZXQgUjo9bmF0aXZlRnJlZUFjdHVhbFN0YWNrU2VuZGVyUHJvamVjdGlvbkRlYzI4IChwOj1wKSAobTo9bSkgKEI6PUIpCiAgbGV0IEY6PW5hdGl2ZUZyZWVBY3R1YWxBbGxTZW5kZXJQaHlzaWNhbFJlYWRGcm9tV2hvbGVQcml2YXRlU3RhY2tEZWMyOCAocDo9cCkgb3JkIHNuZCB2IHJhdwogIGxldCBTOj0obmF0aXZlRnJlZUFjdHVhbEdyYXBoRGVjMjggKHU6PXUpIChmOj1mKSBzbmQgdikubWFwIChldmFsIHJhdykKICBoYXZlIFZkaW06ZmlucmFuayDihIIgVj1tKmQrczo9YnkgcncgW01vZHVsZS5maW5yYW5rX3BpLEZpbnR5cGUuY2FyZF9maW4sbWFzc10KICBvYnRhaW4g4p+ob250b1Msb250b1Asb250b0Usc2VuZCxwcml2LGV4dHJhUmFuayxzdGFja1JhbmssZGlyc+KfqTo9Z29vZAogIGhhdmUga2QgKGk6RmluIChtKzEpKTpmaW5yYW5rIOKEgiAoSyBpKT1kOj1uYXRpdmVGcmVlRXhhY3RQb2xhckRpbWVuc2lvbkZyb21PcmlnaW5hbEFuY2hvck9udG9EZWMyOCBkaW0gb3JkIHYgcmF3IChzbmQgaSkgKG9udG9TIGkpCiAgY2hhbmdlIChtKzEpKih1KzEpK0XiiaRTLnJhbmsgYXQgc2VuZAogIGhhdmUgcGFpZFM6Uy5yYW5rPShtKzEpKih1KzEpK2ZpbnJhbmsg4oSCIOKGkShGaW5zZXQudW5pdi5zdXAgSyk6PQogICAgbmF0aXZlRnJlZU9yaWdpbmFsR3JhcGhSYW5rRXhhY3RseUJvdHRvbU93bmVyQW5jaG9yQmlsbFBsdXNUaGVTYW1lUGh5c2ljYWxTdW1EZWMyOCBvcmQgc25kIHYgcmF3IG9udG9TCiAgaGF2ZSB3aG9sZToo4qiGaSxLIGkpPeKKpDo9YnkKICAgIHJ3IFvihpBGaW5zZXQuc3VwX3VuaXZfZXFfaVN1cF0KICAgIGFwcGx5IFN1Ym1vZHVsZS5lcV9vZl9sZV9vZl9maW5yYW5rX2xlIGxlX3RvcAogICAgcncgW2ZpbnJhbmtfdG9wLE1vZHVsZS5maW5yYW5rX3BpLEZpbnR5cGUuY2FyZF9maW5dCiAgICBjaGFuZ2UgXyDiiaQgZmlucmFuayDihIIg4oaRKEZpbnNldC51bml2LnN1cCBLKQogICAgb21lZ2EKICBoYXZlIEJkaW06ZmlucmFuayDihIIgQjA9ZC1zOj0KICAgIFJlY3Rhbmd1bGFySDMuR2FsZS5BbGxUcnVlUmF3VW5yb3VuZGVkQmVmb3JlU3BlY3RydW1EZWMyOC5hbGxfb3JpZ2luYWxfc2VuZGVyX3BsYW5lc19vZl9kaW1lbnNpb25fZF9yZWFsbHlfc3Bhbm5pbmdfdGhlX3Vucm91bmRlZF9hbWJpZW50X3BheV90aGVfbGl0ZXJhbF96ZXJvX3N1bV9ub2RhbF9zZW5kZXJfZGltZW5zaW9uX2RlYzI4IFZkaW0gSyBrZCB3aG9sZQogIGhhdmUgcmVjb3ZlclAgKGg6RmluIHApOj0KICAgIG5hdGl2ZUZyZWVBY3R1YWxPbmVSZWNlaXZlckZ1bGxDb2x1bW5SYW5rUmVjb3ZlcnNJdHNPcmlnaW5hbE93bmVyRGltZW5zaW9uc0FuZFRydWVEaXJlY3RTdW1EZWMyOCBkaW0gb3JkIChwcnMgaCkgdiByYXcgKG9udG9QIGgpIChwcml2IGgpCiAgaGF2ZSByZWNvdmVyRTo9CiAgICBuYXRpdmVGcmVlQWN0dWFsT25lUmVjZWl2ZXJGdWxsQ29sdW1uUmFua1JlY292ZXJzSXRzT3JpZ2luYWxPd25lckRpbWVuc2lvbnNBbmRUcnVlRGlyZWN0U3VtRGVjMjggZGltIG9yZCBleHRyYSB2IHJhdyBvbnRvRSBleHRyYVJhbmsKICBoYXZlIHdkICh5OlVuaXTiipVGaW4gcCkgKGo6RmluIG0pOmZpbnJhbmsg4oSCIChXIHkgaik9ZDo9YnkKICAgIHJjYXNlcyB5IHdpdGgg4p+o4p+pfGgKICAgIMK3IGV4YWN0IHJlY292ZXJFLjEgagogICAgwrcgZXhhY3QgKHJlY292ZXJQIGgpLjEgagogIGhhdmUgZEV4dHJhOmZpbnJhbmsg4oSCIChEICguaW5sICgpKSk9bSpkOj1ieQogICAgY2hhbmdlIGZpbnJhbmsg4oSCIOKGpSjiqIZqOkZpbiBtLG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoZXh0cmEgaikpPW0qZAogICAgcncgW+KGkEZpbnNldC5zdXBfdW5pdl9lcV9pU3VwXQogICAgZXhhY3QgcmVjb3ZlckUuMi4xCiAgaGF2ZSBxZGltOmZpbnJhbmsg4oSCIChW4qe4RCAoLmlubCAoKSkpPXM6PWJ5CiAgICBoYXZlIGNudDo9KEQgKC5pbmwgKCkpKS5maW5yYW5rX3F1b3RpZW50X2FkZF9maW5yYW5rCiAgICBvbWVnYQogIGhhdmUgaW5qIChoOkZpbiBwKTpGdW5jdGlvbi5JbmplY3RpdmUgKChuYXRpdmVGcmVlQWN0dWFsR3JhcGhEZWMyOCAodTo9dSkgKGY6PWYpIChwcnMgaCkgdikubWFwIChldmFsIHJhdykpLm11bFZlYzo9CiAgICAocmVjb3ZlclAgaCkuMi4yLjEKICBoYXZlIFVlcTriiIBNLE3iiIhVJ+KGlCjiiIBpLE0gaeKIiG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAoc25kIGkpKeKIpyjiiJFpLE0gaSk9MOKIpwogICAgICDiiIBoOkZpbiBwLE0gMOKIiEZpbnNldC51bml2LnN1cCAoZnVuIGo6RmluIG09Pm5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaikpOj0KICAgIG5hdGl2ZUZyZWVBY3R1YWxUcnVlUmVzdHJpY3RlZFBoeXNpY2FsU2VuZGVyTWVtYmVyc2hpcERlYzI4IG9yZCBzbmQgcHJzIHYgcmF3CiAgb2J0YWluIOKfqG1hcHMsXyxf4p+pOj1uYXRpdmVGcmVlQWN0dWFsUGh5c2ljYWxTdGFja0tlcm5lbE1hcHNBbmRJbmplY3RzSW50b0l0c0dlbnVpbmVQb3N0UHJpdmF0ZVNlbmRlcldpdGhvdXRBbnlFeHRyYVJlY2VpdmVySHlwb3RoZXNpc0RlYzI4CiAgICAgIG9yZCBzbmQgcHJzIHYgcmF3IGluaiBVJyBVZXEgcmZsCiAgbGV0IHJ1bjpULm11bFZlY0xpbi5rZXLihpLigpdb4oSCXVUnOj0oRi5jb21wIFQubXVsVmVjTGluLmtlci5zdWJ0eXBlKS5jb2RSZXN0cmljdCBVJyAoZnVuIFcwPT5tYXBzIFcwLnZhbCBXMC5wcm9wZXJ0eSkKICBoYXZlIG9udG86RnVuY3Rpb24uU3VyamVjdGl2ZSBydW46PWJ5CiAgICBpbnRybyBNCiAgICBvYnRhaW4g4p+oVzAsa2UsZXHin6k6PW5hdGl2ZUZyZWVBY3R1YWxFdmVyeVRydWVQb3N0UHJpdmF0ZVBoeXNpY2FsU2VuZGVySGFzQW5FeGFjdFdob2xlTmF0aXZlU3RhY2tLZXJuZWxQcmVpbWFnZURlYzI4CiAgICAgIG9yZCBzbmQgcHJzIHYgcmF3IE0udmFsIE0ucHJvcGVydHkKICAgIGV4YWN0IOKfqOKfqFcwLGtl4p+pLFN1YnR5cGUuZXh0IGVx4p+pCiAgaGF2ZSBsZVU6ZmlucmFuayDihIIgVSfiiaRmaW5yYW5rIOKEgiBULm11bFZlY0xpbi5rZXI6PUxpbmVhck1hcC5maW5yYW5rX2xlX2ZpbnJhbmtfb2Zfc3VyamVjdGl2ZSBvbnRvCiAgY2hhbmdlIEZpbnR5cGUuY2FyZCAoTmF0aXZlRnJlZUFsbFByaXZhdGVTdGFja0NvbHNEZWMyOCBwIG0gQikta+KJpFQucmFuayBhdCBzdGFja1JhbmsKICBoYXZlIGNudDo9VC5tdWxWZWNMaW4uZmlucmFua19yYW5nZV9hZGRfZmlucmFua19rZXIKICBjaGFuZ2UgVC5yYW5rK2ZpbnJhbmsg4oSCIFQubXVsVmVjTGluLmtlcj1maW5yYW5rIOKEgiAoTmF0aXZlRnJlZUFsbFByaXZhdGVTdGFja0NvbHNEZWMyOCBwIG0gQuKGkuKEgikgYXQgY250CiAgcncgW01vZHVsZS5maW5yYW5rX2ZpbnR5cGVfZnVuX2VxX2NhcmRdIGF0IGNudAogIGhhdmUgcGFpZDpmaW5yYW5rIOKEgiBVJ+KJpGs6PWJ5IG9tZWdhCiAgaGF2ZSBzYW1lWjpVJz1aOj1ieQogICAgY2hhbmdlIChTdWJtb2R1bGUucGkgU2V0LnVuaXYgS+KKkyjiiJFpOkZpbiAobSsxKSwoTGluZWFyTWFwLnByb2ogaTooRmluIChtKzEp4oaSVinihpLigpdb4oSCXVYpKS5rZXIp4oqTCiAgICAgICjiqIVoOkZpbiBwLChGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKHBycyBoIGopKSkuY29tYXAgKExpbmVhck1hcC5wcm9qIDApKT0KICAgICAgQjDiipPiqIVoOkZpbiBwLCjiqIZqOkZpbiBtLG5hdGl2ZUZyZWVBY3R1YWxDdXRQb2xhckRlYzI4IG9yZCB2IHJhdyAocHJzIGggaikpLmNvbWFwIChMaW5lYXJNYXAucHJvaiAwKQogICAgc2ltcCBvbmx5IFtGaW5zZXQuc3VwX3VuaXZfZXFfaVN1cF0KICAgIHJmbAogIGhhdmUgemQ6ZmlucmFuayDihIIgWuKJpGs6PWJ5IHJ3IFvihpBzYW1lWl07ZXhhY3QgcGFpZAogIHJlZmluZSDin6hrZCx3ZCx3aG9sZSw/X+KfqQogIGNoYW5nZSBmaW5yYW5rIOKEgiBCMOKJpGQtcyDiiKcgZmlucmFuayDihIIgWuKJpGsg4oinIHPiiaRmaW5yYW5rIOKEgiAoVuKnuEQgKC5pbmwgKCkpKeKIpwogICAgICjiiIAoeTpVbml04oqVRmluIHApIChnOkZpbiBt4oaSViksKOKIgGosZyBq4oiIVyB5IGop4oaSKOKIkWosZyBqKT0w4oaS4oiAaixnIGo9MCniiKcKICAgICAo4oiATTpaLE3iiaAw4oaSc3BhbiDihIIgKFNldC5yYW5nZSBNLnZhbCniipREICguaW5sICgpKT3iiqQpCiAgcmVmaW5lIOKfqEJkaW0ubGUsemQscWRpbS5nZSw/Xyw/X+KfqQogIMK3IGludHJvIHkKICAgIHJjYXNlcyB5IHdpdGgg4p+o4p+pfGgKICAgIMK3IGV4YWN0IHJlY292ZXJFLjIuMi4yCiAgICDCtyBleGFjdCAocmVjb3ZlclAgaCkuMi4yLjIKICDCtyBpbnRybyBNIG56CiAgICBoYXZlIG11Ok0udmFs4oiIVSc6PWJ5IHJ3IFtzYW1lWl07ZXhhY3QgTS5wcm9wZXJ0eQogICAgaGF2ZSBub246TS52YWziiaAwOj1mdW4gaD0+bnogKFN1YnR5cGUuZXh0IGgpCiAgICBvYnRhaW4g4p+oVzAsa2UsZXHin6k6PW5hdGl2ZUZyZWVBY3R1YWxFdmVyeVRydWVQb3N0UHJpdmF0ZVBoeXNpY2FsU2VuZGVySGFzQW5FeGFjdFdob2xlTmF0aXZlU3RhY2tLZXJuZWxQcmVpbWFnZURlYzI4IG9yZCBzbmQgcHJzIHYgcmF3IE0udmFsIG11CiAgICBoYXZlIG53Olcw4omgMDo9YnkKICAgICAgaW50cm8gegogICAgICBhcHBseSBub24KICAgICAgcncgW+KGkGVxLHosbWFwX3plcm9dCiAgICByY2FzZXMgZGlycyBXMCBudyB3aXRoIOKfqHEsYmFk4p+pfHJhbmsKICAgIMK3IGV4YWN0IEZhbHNlLmVsaW0gKGJhZCAoY29uZ3JGdW4gKExpbmVhck1hcC5tZW1fa2VyLm1wIGtlKSBxKSkKICAgIMK3IGhhdmUgcGh5c2ljYWw6PW5hdGl2ZUZyZWVFdmVyeUFjdHVhbEF1Z21lbnRlZEZ1bGxSb3dSYW5rUGF5c1RoZVNhbWVPd25lckRpcmVjdGlvbnNBbmRSZWNlaXZlclN1bURlYzI4IG9yZCBleHRyYSBzbmQgdiByYXcgKFIgVzApIHJhbmsKICAgICAgY2hhbmdlIHNwYW4g4oSCIChTZXQucmFuZ2UgKEYgVzApKeKKlChGaW5zZXQudW5pdi5zdXAgKGZ1biBqOkZpbiBtPT5uYXRpdmVGcmVlQWN0dWFsQ3V0UG9sYXJEZWMyOCBvcmQgdiByYXcgKGV4dHJhIGopKSk94oqkIGF0IHBoeXNpY2FsCiAgICAgIHJ3IFtlcSxGaW5zZXQuc3VwX3VuaXZfZXFfaVN1cF0gYXQgcGh5c2ljYWwKICAgICAgZXhhY3QgcGh5c2ljYWwKCmVuZAplbmQgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAK', 'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.audit.lean': 'aW1wb3J0IEV2ZXJ5QWN0dWFsRnJlZVJlZ3VsYXJQb3NpdGl2ZVByaXZhdGVSYXdSYW5rVGVzdEdpdmVzVGhlVHJ1ZUFic3RyYWN0VW5jdXRBbmRSZXN0cmljdGVkU2VuZGVyUmVjZWl2ZXJQYXltZW50c0ZvclRoZUNvbW1vbk5hdGl2ZUZ1bGxSQ29uc3VtZXJEZWMyOApuYW1lc3BhY2UgUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbDYxMTAKb3BlbiBNYXRyaXggTXZQb2x5bm9taWFsIE1vZHVsZSBMaW5lYXJNYXAgU3VibW9kdWxlIFNldApvcGVuIHNjb3BlZCBCaWdPcGVyYXRvcnMgQ2xhc3NpY2FsCnNldF9vcHRpb24gYXV0b0ltcGxpY2l0IGZhbHNlCm5vbmNvbXB1dGFibGUgc2VjdGlvbgpleGFtcGxlCiAgICB7QiB1IGYgRSBkIG0gcCBzIGs64oSVfShkaW06Qj1kK3UpKG1hc3M6RT1tKmQrcykob3JkOkZpbiBF4omDUmVhbDYxMTBPdXRwdXRzMTYwNiAoQisxKSBmKQogICAgKHNuZDpGaW4gKG0rMSnihpJGaW4gKEIrMSkpKHByczpGaW4gcOKGkkZpbiBt4oaSRmluIChCKzEpKShleHRyYTpGaW4gbeKGkkZpbiAoQisxKSkKICAgICh2OkZpbiAoQisxKeKGkuKEgikocmF3OlUyQ3V0UmF3MTMxNCBCIHUgZuKGkuKEgikKICAgIChnb29kOm5hdGl2ZUZyZWVBY3R1YWxQb3NpdGl2ZVByaXZhdGVVbnJvdW5kZWRSYW5rR29vZERlYzI4IChFOj1FKSBzbmQgcHJzIGV4dHJhIHYgayByYXcpOgogICAgbGV0IEs6PWZ1biBpOkZpbiAobSsxKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChzbmQgaSkKICAgIGxldCBXOj1mdW4gKHk6VW5pdOKKlUZpbiBwKShqOkZpbiBtKT0+bmF0aXZlRnJlZUFjdHVhbEN1dFBvbGFyRGVjMjggb3JkIHYgcmF3IChTdW0uZWxpbSAoZnVuIF89PmV4dHJhIGopIChmdW4gaD0+cHJzIGggaikgeSkKICAgICjiiIBpLGZpbnJhbmsg4oSCIChLIGkpPWQp4oinKOKIgHkgaixmaW5yYW5rIOKEgiAoVyB5IGopPWQp4oinKOKohmksSyBpKT3iiqTiiKcKICAgIF9yb290Xy5SZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsQWxsVW5yb3VuZGVkRGVkaWNhdGVkQW5kU2hhcmVkQmlsbHNEZWMyOC5uYXRpdmVQb3N0cHJpdmF0ZVJvc3RlclBheW1lbnRzRGVjMjggKGQtcykgayBzIDAgSyBXOj1uYXRpdmVGcmVlQWN0dWFsUG9zaXRpdmVQcml2YXRlR29vZFJhd0dpdmVzQWxsVHJ1ZVBoeXNpY2FsUGF5bWVudHNBbmRFeGFjdE93bmVyRGltZW5zaW9uc0ZvclRoZUNvbW1vbkFsbFJhbmtNYXJrQ29uc3VtZXJEZWMyOCBkaW0gbWFzcyBvcmQgc25kIHBycyBleHRyYSB2IHJhdyBnb29kCiNwcmludCBheGlvbXMgbmF0aXZlRnJlZUFjdHVhbFBvc2l0aXZlUHJpdmF0ZUdvb2RSYXdHaXZlc0FsbFRydWVQaHlzaWNhbFBheW1lbnRzQW5kRXhhY3RPd25lckRpbWVuc2lvbnNGb3JUaGVDb21tb25BbGxSYW5rTWFya0NvbnN1bWVyRGVjMjgKZW5kCmVuZCBSZWN0YW5ndWxhckgzLkdhbGUuQWN0dWFsNjExMAo=', 'stage9-source-only-receipt.json': 'ewogICJzdGF0dXMiOiAiU09VUkNFLU9OTFksIHdhaXRzIGZvciBhY3R1YWwgU3RhZ2U4IGFjY2VwdGFuY2UgYW5kIGV4YWN0IHYxMjUgZG9ub3IgZHVhbCByZWNlaXB0LiBObyBuZXcgTGVhbi9LIHJ1bi4iLAogICJvbmx5X3NlbGVjdGVkX29yaWdpbmFsX25vbl90aGVvcmVtX3Jvb3QiOiAiUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbEFsbFVucm91bmRlZERlZGljYXRlZEFuZFNoYXJlZEJpbGxzRGVjMjgubmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IiwKICAib3JpZ2luYWxfZG9ub3Jfc291cmNlX3NoYTI1NiI6ICIwNTMyZDFlNDBhYWUxNzI1NTViZmYyZGIwMzM2Mzg0Mzk2N2M4NTQyYjU3YjA3YTUyYWUxZThlOWQ3YTdmZTNhIiwKICAib2xkX1AxX3NlbGVjdG9yX3Jhd19hbHJlYWR5X2FjY2VwdGVkIjogIjRjMDM5NTQ1NGMyNDkxM2YyMGM1MGVjOTFjMDlkNzJhZGY1YWM3ZjdmMWRjNTU1MWUwYzVhNTJkM2Q3MmM4MWYiLAogICJvbGRfUjIxX2FjdHVhbF9kaW1lbnNpb25fZGVjbGFyYXRpb25fYWxyZWFkeV9zZWxlY3RlZCI6ICJSZWN0YW5ndWxhckgzLkdhbGUuQWxsVHJ1ZVJhd1Vucm91bmRlZEJlZm9yZVNwZWN0cnVtRGVjMjguYWxsX29yaWdpbmFsX3NlbmRlcl9wbGFuZXNfb2ZfZGltZW5zaW9uX2RfcmVhbGx5X3NwYW5uaW5nX3RoZV91bnJvdW5kZWRfYW1iaWVudF9wYXlfdGhlX2xpdGVyYWxfemVyb19zdW1fbm9kYWxfc2VuZGVyX2RpbWVuc2lvbl9kZWMyOCIsCiAgIm9sZF9zdGFnZTlfc291cmNlX3NoYTI1NiI6ICJiMDk0MGNiNTA3ZDEyNDViYWJhNWQ2MGViNmI1YzYxNmY1NmY0NmI0MzYxYWZhZTEzYjU3ZWFhNGZlYTcyNmRhIiwKICAibmV3X3N0YWdlOV9zb3VyY2Vfc2hhMjU2IjogIjAwN2E5MTU2ZWJkMGYwODNmMDJhZmM4NDg4YWJhYzk5NTIwNGQ1MzAxYmI5MDA3MmQ2YjYwMGQ2NmY4ZjlhMWYiLAogICJ1bmNoYW5nZWRfYXVkaXRfc2hhMjU2IjogIjQ0ZTIxMjQxNGQ0MTZhMmU5ZDM2N2UwZGVkY2U1NzdkZGEzNjZiMjdhMjVhMmZmMzc0OWJlYmU0MDJiYjZiMzYiLAogICJjaGFuZ2VkX2ltcG9ydHMiOiBbCiAgICAiQXRBbkFjdHVhbEZ1bGxGcmVlUHJpdmF0ZVJhd1dpdGhBbGxSYW5rVGVzdHNFdmVyeVRydWVDdXRSZWNlaXZlckFuZFN1cnZpdmluZ1BoeXNpY2FsU2VuZGVySXNSZWNvdmVyZWRXaXRoTm9FeHRyYUdlb21ldHJ5RGVjMjgiLAogICAgIkJvdGhTbWFsbEFuZEZ1bGxGcmVlQ2hhcnRTdXBwbGllcnNQYXlUaGVTYW1lVHJ1ZU9yaWdpbmFsU2VuZGluZ0tlcm5lbERpbWVuc2lvbkZyb21UaGVpckFjdHVhbFNwYW5uaW5nT3JpZ2luYWxPd25lcnNBbmROb3RoaW5nRWxzZURlYzI4IiwKICAgICJBQ2hhbmdlT2ZDb29yZGluYXRlc09uVGhlT25lT3JpZ2luYWxOb2RhbEFtYmllbnRDYXJyaWVzVGhlV2hvbGVVbmN1dEdhbGVTZW5kZXJFdmVyeURlZGljYXRlZEZpcnN0T3duZXJDb25kaXRpb25BbmRBbGxBZGRpdGlvbmFsQ29tcG9uZW50c1NpbXVsdGFuZW91c2x5V2l0aG91dExvc2luZ1plcm9EaXJlY3Rpb25zRGVjMjgiCiAgXSwKICAibmV3X2ltcG9ydHMiOiBbCiAgICAiQXRBbkFjdHVhbEZ1bGxGcmVlUHJpdmF0ZVJhd1dpdGhBbGxSYW5rVGVzdHNFdmVyeVRydWVDdXRSZWNlaXZlckFuZFN1cnZpdmluZ1BoeXNpY2FsU2VuZGVySXNSZWNvdmVyZWRXaXRoTm9FeHRyYUdlb21ldHJ5RGVjMjgiLAogICAgIlNlbGVjdGVkT3JpZ2luYWxOYXRpdmVQb3N0cHJpdmF0ZVJvc3RlclBheW1lbnREZWZpbml0aW9uT25FeGFjdEZyZWVQaHlzaWNhbFN0YWdlc0RlYzI5IgogIF0sCiAgInNhbWVfb2JzZXJ2ZWRfbGV4aWNhbF9zcGFjaW5nX2NvdW50IjogNiwKICAic2FtZV9vYnNlcnZlZF9leHBsaWNpdF9zdXBfcmFua19jb2VyY2lvbl9jb3VudCI6IDEsCiAgIm5vX25ld19hc3N1bXB0aW9ucyI6IHRydWUKfQo=', 'STAGE9-OBSERVED-V128-EXACT-LET-B0-AND-ROW-FUNCTION-TYPE-R11.json': 'ewogICJwcmlvcl9leGFjdF9zdGFnZTlfc291cmNlX3NoYTI1NiI6ICIwMDdhOTE1NmViZDBmMDgzZjAyYWZjODQ4OGFiYWM5OTUyMDRkNTMwMWJiOTAwNzJkNmI2MDBkNjZmOGY5YTFmIiwKICAibmV3X3NvdXJjZV9zaGEyNTYiOiAiZjhjZjllMmVmY2NhYzI0MTE1MjMzNDJiOGNjNjA0OWE4NzFkOTJmMzk2NjQ3YmZmNGYyYTE0OTE3YWQ3MWMxOSIsCiAgInVuY2hhbmdlZF9hdWRpdF9zaGEyNTYiOiAiNDRlMjEyNDE0ZDQxNmEyZTlkMzY3ZTBkZWRjZTU3N2RkYTM2NmIyN2EyNWEyZmYzNzQ5YmViZTQwMmJiNmIzNiIsCiAgIm9ic2VydmVkX2FjdHVhbF9qb2IiOiAxNjE5NTMzMjU5MDEsCiAgImV4YWN0bHlfdHdvX29ic2VydmVkX2xpbmU4NF85Ml9jb3JyZWN0aW9ucyI6ICJzYW1lWiBhZnRlciBzaW1wIHJlbWFpbnMgQjAgZGVmaW5pdGlvbmFsbHkgaWRlbnRpY2FsIGxlZnQgaGFuZCB0ZXJtLCBleHBsaWNpdCByZmw7IGV4cGxpY2l0IG9yaWdpbmFsIHJvdyBpbmRleCBhbmQgZzpGaW4gbVx1MjE5MlYgdHlwZSwgbm8gcXVhbnRpZmllciBhbHRlcmF0aW9uIiwKICAibm9fcHJvb2ZfbG9naWNfb3Jfc3RhdGVtZW50X2NoYW5nZSI6IHRydWUKfQo=', 'STAGE9-OBSERVED-V131-ONLY-QUALIFIED-ORIGINAL-DEFINITION-AND-EXACT-SUP-DEF-EQUALITY-R12.json': 'ewogICJwcmlvcl9SMTFfc291cmNlX3NoYSI6ICJmOGNmOWUyZWZjY2FjMjQxMTUyMzM0MmI4Y2M2MDQ5YTg3MWQ5MmYzOTY2NDdiZmY0ZjJhMTQ5MTdhZDcxYzE5IiwKICAicHJpb3JfUjExX2F1ZGl0X3NoYSI6ICI0NGUyMTI0MTRkNDE2YTJlOWQzNjdlMGRlZGNlNTc3ZGRhMzY2YjI3YTI1YTJmZjM3NDliZWJlNDAyYmI2YjM2IiwKICAibmV3X3NvdXJjZV9zaGEiOiAiZjFkMmQ3YTg4OTU3OTljNjVhYTBhNDMwM2Q2MmYxOGNjMzNiNWVlMWFiMzM3ZDJkNDlkYjQ1ZWI3YzEyY2QxYSIsCiAgIm5ld19hdWRpdF9zaGEiOiAiYmVmMzUxNzU1MmEyNmFhNGI1ZTRiYjMxYzZhOWRmOTI5N2NjODY0Y2IxZDRmYWNmOWFiMWViMTYyNDNjYjNkMiIsCiAgIm9ic2VydmVkX2pvYiI6IDE2MjIxNTU5OTc3MywKICAib2JzZXJ2ZWRfcnVuIjogNTI0Mzg1NDU4NzksCiAgImFjdHVhbF9lcnJvcnMiOiBbCiAgICAibGluZTYgdW5rbm93biBuYW1lc3BhY2UgYmVjYXVzZSB0aGUgZXhhY3Qgc3RvY2sga2VybmVsLWdlbmVyYXRlZCBkZWZpbml0aW9uIHJhdyBoYXMgbm8gZm9ybWVyIGZyb250ZW5kIG5hbWVzcGFjZSByZWdpc3RyYXRpb247IGxpbmUyNSB1bmtub3duIHVucXVhbGlmaWVkIG9yaWdpbmFsIG5hbWUuIFVzZSBzYW1lIGZ1bGwgbmFtZSBfcm9vdF8uUmVjdGFuZ3VsYXJIMy5HYWxlLkFjdHVhbEFsbFVucm91bmRlZERlZGljYXRlZEFuZFNoYXJlZEJpbGxzRGVjMjgubmF0aXZlUG9zdHByaXZhdGVSb3N0ZXJQYXltZW50c0RlYzI4IGluIGJvdGggc291cmNlIGFuZCB0eXBlZCBleGFtcGxlLiIsCiAgICAibGluZTQ3IG9tZWdhIGRpc3Rpbmd1aXNoZWQgZmlucmFuayAoRmluc2V0LnVuaXYuc3VwIEspIGFuZCBmaW5yYW5rIChGaW5zZXQudW5pdi5zdXAgZnVuIGk9PksgaSk7IGV4cGxpY2l0bHkgY2hhbmdlIG9ubHkgUkhTIHRvIHRoZSBkZWZpbml0aW9uYWxseSBpZGVudGljYWwgcmFuayBleHByZXNzaW9uLiBTYW1lIGV4YWN0IGluZXF1YWxpdHkuIgogIF0sCiAgIm9yaWdpbmFsX3NhbWVfbWF0aGVtYXRpY2FsX3Byb29mX2FuZF90eXBlIjogdHJ1ZSwKICAiYWN0dWFsX3N0YWdlOF9yZXBsYXkiOiBmYWxzZSwKICAib2xkX3NlbGVjdG9yX3JlcGxheSI6IGZhbHNlLAogICJhY3R1YWxfc3RhZ2U4X29ubHlfbG9hZCI6IHRydWUKfQo='}.items():(Q/n).write_bytes(base64.b64decode(b64,validate=True))
meta=json.loads((Q/'STAGE9-OBSERVED-V131-ONLY-QUALIFIED-ORIGINAL-DEFINITION-AND-EXACT-SUP-DEF-EQUALITY-R12.json').read_text());assert H((Q/'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.lean').read_bytes())==meta["new_source_sha"] and H((Q/'EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28.audit.lean').read_bytes())==meta["new_audit_sha"]
print('REUSED_ACTUAL_V128_NATIVE_POSTPRIVATE_DEFINITION_NO_PREVIOUS_PROOF_REPLAY',pin['original_actual_raw_sha256'],flush=True)

# Independently restore the actual v131 Stage8 archive without frontend,
# stock generator, or leanchecker replay of the prior accepted theorem.
stage8pin={'commit': 'fcb04f0902adfd7dcd4a659da3966bca9bf02329', 'path': 'Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/162215599773-H3-Actual-Free-Positive-Private-Original-Physical-First-Stage-8-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt', 'text_bytes': 211197, 'text_sha': '7d841934e326e25d2f6882d2a0b0b0a5a9157a8c2af440b80312b823db18437d', 'blob': 'be77aa54bdb832337e0110a2bae5ff7ce1f71d11', 'archive_bytes': 158396, 'archive_sha': '97e76819eef06cbc917b6347e27d7f59c23dc1fc70fc45a36152c76981d37980', 'raw_sha': '2f962118b6cc3765f54c988df9d783d1e8ab6cf67d7b0abbbc125ee50392953b', 'raw_bytes': 553648, 'library_file_id': 'libfile_fde3_f-4e0ec72d3ab0819195ba0f8b62e64085_d793ecd50af08191a0a41d7e23b43661', 'actual_job': 162215599773, 'source_sha': 'eae0f518a0b38ef8e9d8b19911a633e865d11821c3ca9dac1eb151a1d9c65478', 'audit_sha': 'd4d8258d00f2ac71a8dc9a9f3ff43e212ae76bf0ad5e4843409532a4d8c389d1'}
stage8='ActualFullWidthFreeNativePositivePrivateBeforeSpectrumRankWitnessAtEveryOriginalJointRosterFromTheTruePaperIntegerPaymentsDec28'
stage8text=get(stage8pin['commit'],stage8pin['path'])
assert len(stage8text)==stage8pin['text_bytes'] and H(stage8text)==stage8pin['text_sha']
stage8z=base64.b64decode(b''.join(stage8text.split()),validate=True)
assert len(stage8z)==stage8pin['archive_bytes'] and H(stage8z)==stage8pin['archive_sha']
stage8fs=unpack(stage8z);assert len(stage8fs)-1==18
raw8=stage8fs[stage8+'.olean'];assert len(raw8)==stage8pin['raw_bytes'] and H(raw8)==stage8pin['raw_sha']
assert H(stage8fs[stage8+'.lean'])==stage8pin['source_sha'] and H(stage8fs[stage8+'.audit.lean'])==stage8pin['audit_sha']
for phase in ['STRICT','TYPE-AXIOMS','INDEPENDENT-K']:assert b'Exit status: 0' in stage8fs[stage8+'-'+phase+'.log']
assert b'replaying '+stage8.encode() in stage8fs[stage8+'-INDEPENDENT-K.log']
rec8=json.loads(stage8fs[stage8+'-EXACT-TYPES-AXIOMS.json']);root8='RectangularH3.Gale.Actual6110.actual_free_native_positive_private_preland_has_the_true_original_all_and_stacked_rank_tests_on_one_raw_for_each_joint_original_roster_dec28'
assert rec8['exact_type_examples']==1 and set(rec8['axioms'])=={root8} and set(rec8['axioms'][root8])=={'propext','Classical.choice','Quot.sound'}
assert not (R/(stage8+'.olean')).exists()
(R/(stage8+'.olean')).write_bytes(raw8)
(Q/'actual-v131-stage8-restored').mkdir()
for n,b in stage8fs.items():(Q/'actual-v131-stage8-restored'/n).write_bytes(b)
(R/'REUSED-ACTUAL-V131-STAGE8-EXACT-RAW.json').write_text(json.dumps({'pin':stage8pin,'actual_prior_strict_exact_type_independent_K_receipt':rec8,'old_proof_replay':False},indent=2)+'\n')
print('REUSED_ACTUAL_V131_STAGE8_RAW_NO_PREVIOUS_PROOF_REPLAY',stage8pin['raw_sha'],flush=True)

EXACT_V128_RESTORE_ONE_ACCEPTED_DEFINITION_ONLY
Q="$CAP/positive-stage9-exact-v125"
Sel=SelectedOriginalNativePostprivateRosterPaymentDefinitionOnExactFreePhysicalStagesDec29
Stage9=EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28

# ONLY old accepted Stage9 raw load. Exact original source and proof receipts:
# no regeneration or independent old kernel replay.
PIN="$W/ACTUAL-STAGE9-IMMUTABLE-PIN.json"
cat > "$PIN" <<'H3_STAGE9_ACCEPTED_PIN'
{
  "module": "EveryActualFreeRegularPositivePrivateRawRankTestGivesTheTrueAbstractUncutAndRestrictedSenderReceiverPaymentsForTheCommonNativeFullRConsumerDec28",
  "actual_root": "RectangularH3.Gale.Actual6110.nativeFreeActualPositivePrivateGoodRawGivesAllTruePhysicalPaymentsAndExactOwnerDimensionsForTheCommonAllRankMarkConsumerDec28",
  "actual_accepted": true,
  "actual_strict_exact_type_independent_K": true,
  "remote_readback": true,
  "library_readback": true,
  "git": "9c162b3efcde20fed428eed0e6abbad7f2bab0bc",
  "path": "CI-REMOTE/Returns/162269944925-H3-Actual-Free-Positive-Private-Stage9-True-Same-Raw-Physical-Payments-For-Shared-Original-All-R-Consumer-Dec29.tar.xz.b64.txt",
  "git_blob": "367ddecb6d8d6a632ee1761150c281e329d2b5e8",
  "representation": "base64",
  "archive_bytes": 222572,
  "archive_sha": "f5e21748714ed4685e9d80b7ad3cc1860894b738ad501326669b6a695d542b5b",
  "sha_members": 17,
  "source_sha": "f1d2d7a8895799c65aa0a4303d62f18cc33b5ee1ab337d2d49db45eb7c12cd1a",
  "audit_sha": "bef3517552a26aa4b5e4bb31c6a9df9297cc864cb1d4facf9ab1eb16243cb3d2",
  "raw_bytes": 814088,
  "raw_sha": "10d10ee392c95c7fa15b6e0333f46109ba1716691a625cd92bb232388745d301",
  "library_file_id": "libfile_fde3_f-b253b1653c1c8191aa8d0f0149593858_d793ecd50af08191a0a41d7e23b43661",
  "file_id": "file_00000000d2c092128f6e923662029bcb",
  "run": 52454990137,
  "job": 162269944925,
  "strict_seconds": 2.27,
  "type_audit_seconds": 1.39,
  "independent_K_seconds": 2.42,
  "std3": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "same_original_prior_Stage8": "2f962118b6cc3765f54c988df9d783d1e8ab6cf67d7b0abbbc125ee50392953b",
  "same_original_prior_selected_nativePostprivate": "3197113476634fd9e7c9a753d7dd387349f490d6e08328683a316814e860d5bf",
  "old_proof_replay": false
}
H3_STAGE9_ACCEPTED_PIN
export H3_STAGE9_ACTUAL_PIN="$PIN"
python3 - "$PIN" "$R" <<'RESTORE_STAGE9_EXACT_RAW_ONLY'
import pathlib,sys,json,hashlib,base64,tarfile,io,urllib.request,time,re
P,R=map(pathlib.Path,sys.argv[1:]);q=json.loads(P.read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
name=q['module'];root=q['actual_root']
u='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+q['git']+'/'+q['path']
for i in range(3):
 try:
  with urllib.request.urlopen(u,timeout=90)as f:data=f.read(2*q['archive_bytes']+65536)
  break
 except OSError:
  if i==2:raise
  time.sleep(2*(i+1))
b=base64.b64decode(b''.join(data.split()),validate=True)if q['representation']=='base64'else data
assert len(b)==q['archive_bytes'] and H(b)==q['archive_sha']
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 fs={}
 for m in t:
  z=pathlib.PurePosixPath(m.name)
  assert m.isfile() and not z.is_absolute() and '..'not in z.parts and m.name not in fs
  fs[m.name]=t.extractfile(m).read()
led={n:h for h,n in [l.split('  ',1)for l in fs['SHA256SUMS'].decode().splitlines()]}
assert set(led)|{'SHA256SUMS'}==set(fs) and all(H(fs[n])==h for n,h in led.items())
if 'sha_members' in q:assert len(led)==q['sha_members']
assert H(fs[name+'.lean'])==q['source_sha'] and H(fs[name+'.audit.lean'])==q['audit_sha']
raw=fs[name+'.olean'];assert len(raw)==q['raw_bytes']and H(raw)==q['raw_sha']
r=json.loads(fs[name+'-EXACT-TYPES-AXIOMS.json']);assert r['exact_type_examples']==1 and set(r['axioms'])=={root} and set(r['axioms'][root])<={'propext','Classical.choice','Quot.sound'}
for n in ['STRICT','TYPE-AXIOMS','INDEPENDENT-K']:assert b'Exit status: 0'in fs[name+'-'+n+'.log']
assert b'replaying '+name.encode()in fs[name+'-INDEPENDENT-K.log']
p=R/(name+'.olean');assert not p.exists();p.write_bytes(raw)
(R/'REUSED-ACTUAL-STAGE9-EXACT-RAW-NO-REPLAY.json').write_text(json.dumps({'pin':q,'actual_type_std3_receipt':r,'old_proof_replayed':False,'old_K_replayed':False},indent=2)+'\n')
print('REUSED_EXACT_ACTUAL_STAGE9_RAW_NO_PREVIOUS_LEAN_REPLAY',q['raw_sha'],flush=True)
RESTORE_STAGE9_EXACT_RAW_ONLY
# Stage11 source-only exact39 original raw pack.  Actual Stage10 both
# selected71 and ordinary raw restored byte-exact, not replayed. No old P3
# or free stage proof reconstruction. Single original root14 selector.
export H3_STAGE11_SOURCE_DIR="$W/stage11-exact-source"
mkdir "$H3_STAGE11_SOURCE_DIR"
python3 - "$H3_STAGE11_SOURCE_DIR" <<'STAGE11_EXACT_39'
import pathlib,sys,json,tarfile,io,hashlib,urllib.request,time,concurrent.futures
d=pathlib.Path(sys.argv[1]);p=json.loads('{"git":"0b8ccd10b3a66ee3c6c44e2027b73ff5e9a33084","prefix":"Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/","archive_bytes":2551716,"archive_sha":"7113fcf07da318e8f2790c16db37a7b6b18b8e42f8192ad9d8c01d74c3a721d5","archive_members":72,"parts":[{"name":"H3-U2-Stage11-After-Actual-Stage10-Exact-39-Original-Raws-Static148-No-Project-Missing-Five-Fixed-Stock-Roots-Source-Only-Dec29.tar.xz.part000","bytes":524288,"sha":"e956d711b642489410f9c8725366111e177c3e89c78d1b5f43f6dfd474837dea","blob":"1e5cb8f9649c7aa0e1e417515bac340b2650f689"},{"name":"H3-U2-Stage11-After-Actual-Stage10-Exact-39-Original-Raws-Static148-No-Project-Missing-Five-Fixed-Stock-Roots-Source-Only-Dec29.tar.xz.part001","bytes":524288,"sha":"5a41766104b3a78107fc27450f6699f51320528a34391afd76dbbe38852bb69f","blob":"6f7b50e612a86d9adbdb15b35a79ab75bddcd108"},{"name":"H3-U2-Stage11-After-Actual-Stage10-Exact-39-Original-Raws-Static148-No-Project-Missing-Five-Fixed-Stock-Roots-Source-Only-Dec29.tar.xz.part002","bytes":524288,"sha":"5687e40f6ab67c01d69549c0e4a37a0ea2d8a3103063a0cb6e7ecdcac51bbf42","blob":"feb69b21d5615e12fb3439c01609f54886144fc1"},{"name":"H3-U2-Stage11-After-Actual-Stage10-Exact-39-Original-Raws-Static148-No-Project-Missing-Five-Fixed-Stock-Roots-Source-Only-Dec29.tar.xz.part003","bytes":524288,"sha":"5b5a30bd6c82a040a62d74386720a0babd807dfa453fc75a48d3711e0ea7d813","blob":"af6560b21602ee0a84f5111471de6d113befb8cc"},{"name":"H3-U2-Stage11-After-Actual-Stage10-Exact-39-Original-Raws-Static148-No-Project-Missing-Five-Fixed-Stock-Roots-Source-Only-Dec29.tar.xz.part004","bytes":454564,"sha":"5d9c55609443a8144becfb3777abf3baf76af1aeb40644c556f3855ea0336716","blob":"cb0bc7b3823fe013965cd7c577e2390989ef7d37"}]}')
H=lambda b:hashlib.sha256(b).hexdigest()
def get(q):
 path=p['prefix']+q['name'];u='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['git']+'/'+path
 for n in range(3):
  try:
   with urllib.request.urlopen(u,timeout=90)as h:b=h.read(q['bytes']+1)
   break
  except OSError:
   if n==2:
    # Same exact immutable object official Contents API raw response;
    # not a substitute source. Always verify full raw SHA/blob below.
    u='https://api.github.com/repos/miracleyacchi-lab/open-math-research/contents/'+path+'?ref='+p['git']
    req=urllib.request.Request(u,headers={'Accept':'application/vnd.github.raw+json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'H3-exact-original-source'})
    with urllib.request.urlopen(req,timeout=90)as h:b=h.read(q['bytes']+1)
    break
   time.sleep(3*(n+1))
 assert len(b)==q['bytes'] and H(b)==q['sha'] and hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==q['blob']
 return b
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as ex:bb=b''.join(ex.map(get,p['parts']))
assert len(bb)==p['archive_bytes'] and H(bb)==p['archive_sha']
with tarfile.open(fileobj=io.BytesIO(bb),mode='r:xz')as t:
 fs={}
 for m in t:
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.name not in fs
  fs[m.name]=t.extractfile(m).read()
led={n:h for h,n in [l.split('  ',1)for l in fs['SHA256SUMS'].decode().splitlines()]}
assert len(fs)==p['archive_members']==72 and set(led)|{'SHA256SUMS'}==set(fs) and all(H(fs[n])==h for n,h in led.items())
for n,b in fs.items():(d/n).write_bytes(b)
print('VERIFIED_STAGE11_EXACT_39_SOURCE_RAW_PACK_72_MEMBERS',p['archive_sha'],flush=True)
STAGE11_EXACT_39
export W R CAP fixed_bin STDPATH RV
export H3_STAGE10_ACTUAL_PIN="$H3_STAGE11_SOURCE_DIR/ACTUAL-STAGE10-R3-FINAL-DUAL-PIN.json"
bash "$H3_STAGE11_SOURCE_DIR/run-only-Stage11-one-root-and-original-free-Grid-after-actual-Stage10.template.sh"
