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
 (7,'cf4b7e1df7b826f24d31dedbd0d555b7b94e24d3','Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161679274567-H3-Actual-Free-Native-Stage6-R3-And-Stage7-Compact-Stage-7-Exact-Types-And-Independent-K-Dec28.tar.xz.b64.txt',121468,'5a31be8e1e0508dc9678fea57f13e8493da28c707d27eedeb5fc8f68b4e27a61',20,'ActualFullWidthFreePZeroOriginalNativeGraphAndAugmentedAllSenderDirectionRankPredicateIsOpenOnTheOneUnchangedRawLDec28R2','4c1a5f2c830df5ff309b728917fe4108f26790d7870b437e31c2cb1547d4de1b',7)]:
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
mapfile -t DIRECT < <(cat "$W/cap/base/mathlib-cache-roots.txt" "$W/cap/additional-mathlib-cache-roots.txt" "$W/cap/STAGE7-EXACT-ADD-MATHLIB-CACHE-ROOTS.txt" "$W/cap/ONLY-OLD-SPECTRAL-STANDARD-ADD-CACHE-ROOTS.txt" | LC_ALL=C sort -u)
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
for row in old+new+more7+more8:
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
wanted=set((cap/'ALL-STAGE7-PLUS-OLD-EXACT-SPECTRAL-STANDARD-NAMES.txt').read_text().splitlines())
assert set(lookup)==wanted and len(wanted)==4419
assert matched==6*4419 and absent==0,(matched,absent)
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
cp "$CAP/$m8.lean" "$CAP/$m8.audit.lean" "$CAP/$selspec.requested-original-decls.txt" "$CAP/$selspec.parent-imports.txt" "$CAP/$genspec.lean" "$CAP/AuditSelectedActualFreeNativeRegularOriginalSpectralRootsDec28.lean" "$CAP/EXACT-STAGE8-TYPE-AXIOM-NAMES.json" "$CAP/STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json" "$R/"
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
# Unaccepted selected candidate is returnable only after exact generator
# doCheck replay succeeds; next run may reuse this raw for pending checks.
emit_spec_candidate() {
 local fail="$1" d="$W/selected-spectral-candidate" outname artifact
 mkdir "$d"
 cp "$selspec.olean" "$selspec.olean.selected.tsv" "$selspec.olean.compared.tsv" "$selspec.requested-original-decls.txt" "$selspec.parent-imports.txt" "$genspec.lean" AuditSelectedActualFreeNativeRegularOriginalSpectralRootsDec28.lean SPEC-GENERATOR-STRICT.log SPEC-KERNEL-REPLAY.log CAPSULE-PIN.txt STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json "$d/"
 for f in SPEC-SELECTED-INDEPENDENT-K.log SPEC-SELECTED-TYPE-AXIOMS.log SPEC-SELECTED-TYPES-AXIOMS.json;do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: original exact selected generator doCheck replay passed; pending $fail. No official effect." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/spec-candidate-sums";cp "$W/spec-candidate-sums" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Selected-Original-R19-Spectral-PZero-Exact-Replay-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
# Prior stage7 actually accepted raw. New proof only selects exact already
# checked R19 and required original spectral definitions, then consumes it
# on the actual positive-free physical table.
(for f in "$CAP"/spectral-donor/*.olean "$CAP"/base/raw/*.olean;do printf '%s\t%s\n' "$(basename "$f" .olean)" "$f";done) > spectral-exact-raw-providers.tsv
export H3_VERIFIED_REAL_PROVIDERS="$R:$CAP/base/raw:$STDPATH:$RV"
if ! /usr/bin/time -v timeout 180 "$fixed_bin/lean" -j1 -M5500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$genspec.lean" > SPEC-GENERATOR-STRICT.log 2>&1;then tail -100 SPEC-GENERATOR-STRICT.log;exit 81;fi
if ! /usr/bin/time -v timeout 360 "$fixed_bin/lean" -j1 -M5500 --run "$genspec.lean" "$selspec.parent-imports.txt" spectral-exact-raw-providers.tsv "$selspec.requested-original-decls.txt" "$CAP/old-selected-138-exact-names.txt" "$selspec" "$R/$selspec.olean" > SPEC-KERNEL-REPLAY.log 2>&1;then tail -160 SPEC-KERNEL-REPLAY.log;exit 82;fi
grep -E 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE [1-9][0-9]*|ORIGINAL_REQUIRED' SPEC-KERNEL-REPLAY.log
if ! /usr/bin/time -v timeout 300 "$fixed_bin/leanchecker" -v "$selspec" > SPEC-SELECTED-INDEPENDENT-K.log 2>&1;then tail -120 SPEC-SELECTED-INDEPENDENT-K.log;emit_spec_candidate K;exit 84;fi
grep -F "replaying $selspec" SPEC-SELECTED-INDEPENDENT-K.log
if ! /usr/bin/time -v timeout 220 "$fixed_bin/lean" -j1 -M5500 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelectedActualFreeNativeRegularOriginalSpectralRootsDec28.lean > SPEC-SELECTED-TYPE-AXIOMS.log 2>&1;then tail -130 SPEC-SELECTED-TYPE-AXIOMS.log;emit_spec_candidate TYPE-AXIOMS;exit 83;fi
if ! python3 - "$selspec" <<'SPECAUDIT'
import re,json,sys
from pathlib import Path
m=sys.argv[1];s=Path('SPEC-SELECTED-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
want=set(Path(m+'.requested-original-decls.txt').read_text().splitlines());assert len(want)==4
r={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<={'propext','Classical.choice','Quot.sound'} and n not in r;r[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in r;r[n]=[]
assert set(r)==want,(r,want)
assert Path('AuditSelectedActualFreeNativeRegularOriginalSpectralRootsDec28.lean').read_text().count('#check (@')==len(want)
Path('SPEC-SELECTED-TYPES-AXIOMS.json').write_text(json.dumps({'exact_types':len(want),'axioms':r,'original_R19_term_not_regenerated':True},indent=2)+'\n')
SPECAUDIT
then emit_spec_candidate TYPE-AXIOMS-RECEIPT;exit 83;fi
ds="$W/returned-spectral-selected";mkdir "$ds"
cp "$selspec.olean" "$selspec.olean.selected.tsv" "$selspec.olean.compared.tsv" "$selspec.requested-original-decls.txt" "$selspec.parent-imports.txt" "$genspec.lean" "$CAP/old-selected-138-exact-names.txt" AuditSelectedActualFreeNativeRegularOriginalSpectralRootsDec28.lean SPEC-GENERATOR-STRICT.log SPEC-KERNEL-REPLAY.log SPEC-SELECTED-TYPE-AXIOMS.log SPEC-SELECTED-TYPES-AXIOMS.json SPEC-SELECTED-INDEPENDENT-K.log CAPSULE-PIN.txt STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json exact-donor-and-standard-index.json standard-facets.log "$ds/"
(cd "$ds";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/spec-sums";cp "$W/spec-sums" SHA256SUMS
outname=H3-Actual-Selected-Original-R19-Spectral-Free-PZero-Exact-Kernel-On-Accepted-Preland-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
emit_stage8_candidate() {
 local fail="$1" d="$W/stage8-unaccepted-candidate" outname artifact
 mkdir "$d"
 cp "$m8.olean" "$m8.lean" "$m8.audit.lean" "$m8-STRICT.log" CAPSULE-PIN.txt standard-facets.log "$d/"
 for f in "$m8-INDEPENDENT-K.log" "$m8-TYPE-AXIOMS.log" "$m8-EXACT-TYPES-AXIOMS.json";do if [[ -f "$f" ]];then cp "$f" "$d/";fi;done
 sha256sum "$m7.olean" "$selspec.olean" > "$d/EXACT-PHYSICAL-PARENTS.txt"
 printf '%s\n' "UNACCEPTED CANDIDATE ONLY: ordinary strict passed; pending $fail. No official effect." > "$d/UNACCEPTED-CANDIDATE-STATUS.txt"
 (cd "$d";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/stage8-candidate-sums";cp "$W/stage8-candidate-sums" SHA256SUMS
 outname=H3-UNACCEPTED-CANDIDATE-Actual-Free-Native-Stage8-Strict-Raw-Pending-$fail-Dec28.tar.xz
 artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
 emit_verified_return "$artifact" "$outname")
}
m="$m8"
if ! /usr/bin/time -v timeout 260 "$fixed_bin/lean" -j1 -M5500 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m-STRICT.log" 2>&1;then tail -160 "$m-STRICT.log";exit 75;fi
if ! /usr/bin/time -v timeout 300 "$fixed_bin/leanchecker" -v "$m" > "$m-INDEPENDENT-K.log" 2>&1;then tail -100 "$m-INDEPENDENT-K.log";emit_stage8_candidate K;exit 77;fi
grep -F "replaying $m" "$m-INDEPENDENT-K.log"
if ! /usr/bin/time -v timeout 220 "$fixed_bin/lean" -j1 -M5500 -DwarningAsError=true -Ddebug.skipKernelTC=false "$m.audit.lean" > "$m-TYPE-AXIOMS.log" 2>&1;then tail -140 "$m-TYPE-AXIOMS.log";emit_stage8_candidate TYPE-AXIOMS;exit 76;fi
if ! python3 - "$m" <<'AUDIT'
import re,json,sys
from pathlib import Path
m=sys.argv[1];s=Path(m+'-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
ns='RectangularH3.Gale.Actual6110.'
names=json.loads(Path('EXACT-STAGE8-TYPE-AXIOM-NAMES.json').read_text());assert len(names)==3
want={ns+n for n in names};allowed={'propext','Classical.choice','Quot.sound'};found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<=allowed and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==want,(found,want)
assert Path(m+'.audit.lean').read_text().count('#check (@')==len(names)
Path(m+'-EXACT-TYPES-AXIOMS.json').write_text(json.dumps({'exact_type_examples':len(names),'axioms':found,'official_effect':'none; actual further original geometry proof separate'},indent=2)+'\n')
AUDIT
then emit_stage8_candidate TYPE-AXIOMS-RECEIPT;exit 76;fi
delta="$W/returned-stage-8";mkdir "$delta"
cp "$m.olean" "$m.lean" "$m.audit.lean" "$m-STRICT.log" "$m-TYPE-AXIOMS.log" "$m-EXACT-TYPES-AXIOMS.json" "$m-INDEPENDENT-K.log" CAPSULE-PIN.txt exact-donor-and-standard-index.json EXACT-STAGE8-TYPE-AXIOM-NAMES.json STAGE8-ACTUAL-R19-AND-R16-AND-OLD-RAW-PROVENANCE.json REUSED-ACTUAL-STAGE{1,2,3,4,5,6,7}-RECEIPT.json REUSED-EXACT-SELECTED-OLD-ROOTS.json standard-facets.log "$delta/"
sha256sum "$sel.olean" "$m1.olean" "$m2.olean" "$m3.olean" "$m4.olean" "$m5.olean" "$m6.olean" "$m7.olean" "$selspec.olean" > "$delta/EXACT-REAL-PRELAND-PARENT-SHA256SUMS.txt"
(cd "$delta";find . -maxdepth 1 -type f -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/sums-stage-8";cp "$W/sums-stage-8" SHA256SUMS
outname=H3-Actual-Free-Native-Same-Regular-Original-Physical-Raw-Stage-8-Exact-Types-And-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
