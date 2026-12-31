# W13×13 rank94 exact historical reuse/DFS audit and replay 2039

Status source-only and exact read-only old raw audit. No new Lean/rank/original physical computation. Stage004–009 selected work dirs observed absent. Existing actual r93/r96 stages001–003 preserved. Current disk1,696,636 KiB (only18,914 KiB above 1,677,722 KiB); mem9,115,808 KiB. Parent must enforce current stricter disk gate and custody one stage at a time. Do not remove original/accepted dependencies or lower gate.

## Original exact theorem
FAReal1317.grid_span_13_13_30_94 : RectangularH3.GridSpan 13 13 30 94.
Original raw ROOT line9599 in jdirect-low-three-roots93-94-96-raw-census2039-v5/raw.log:
ROOT FAReal1317.grid_span_13_13_30_94 /workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base/old/parent/RealJoin47.olean RectangularH3.GridSpan (OfNat.ofNat.{0} Nat 13 (instOfNatNat 13)) (OfNat.ofNat.{0} Nat 13 (instOfNatNat 13)) (OfNat.ofNat.{0} Nat 30 (instOfNatNat 30)) (OfNat.ofNat.{0} Nat 94 (instOfNatNat 94)).
RealJoin47.olean SHA9ce89250180b5e567bb67566bb34a0a554fb5ca552561584c7e72309433a5774, three restored byte-identical paths:
- h3-dot-base-recovery/base/old/parent/RealJoin47.olean (original pinned raw source)
- h3-dot-base-recovery/base/v/recovered/H3Work/finish/chain/RealJoin47.olean
- h3-dot-base-recovery/base/v/check65/local-objects/RealJoin47.olean.
PaperPackage38/references/JDirect.lean lines8 and78–79 references exact theorem. No standalone RealJoin47.lean source found. Direct importing whole old graph risks collision with current selected GridSpan; original selective graft exact route.

Immediate root dependencies FAReal1317.full_forty_seven and RectangularH3.Backwards107.OriginalOrbit.TwoActual.same_physical_forty_seven_blocks_suffice_independently_of_their_certificate_encoding_Dec25. First closure1147 new, second33, overlap14 plus root=1167. Physical full_forty_seven references 46 native wide inverse data declarations and46 sector inverse proofs plus other true data/sector0; no abstract rank assumption permitted.

## Exact read-only executable DFS audit (already run)
Run under h3-dot-fa-graft2039. Only reads files. Original input hashes pinned:
~~~python
from pathlib import Path
from hashlib import sha256
from collections import defaultdict,Counter
P=Path('jdirect-low-three-priority-stage-plan2039-v1')
files={
 'jdirect-low-three-roots93-94-96-raw-census2039-v5/raw.log':'21181926810a4bcd5c13b7ea23d9c2a85777f29e0ae1cf1fe66788308d9a8f73',
 'jdirect-low-three-compare2039-v1/generated-family-graph.log':'9ba0af125106c0ebb14884b582c33e165ab97cc80d2daef373d1a088901a7752',
 'w1313-joint-selected-all15-raw-compare2039-v1/generated-family-graph.log':'b5afcb856b73c27966066c38e4802c894bd5e1b203939a4567aac272699f163b',
 'jdirect-low-three-source-plan2039-v5/metadata/accepted-terminal-map.tsv':'96ad9e89563c6d1dacd7f191a2fa349e49c23b2790c576b6c59ce6baa1c56ebc',
 'w1313-joint-selected-all15-inventory2039-v1/inventory/accepted-terminal-map.tsv':'83e51715575db001a8082eb62ba541d4af33f1da2c434eee5fb3192354bf4736',
 'jdirect-low-three-priority-stage-plan2039-v1/SOURCE.sha256':'4ea93039023e734b23303abd49f2ed1dc0429c71be6ba25614f140c2b7b9b2e1'}
def H(p):return sha256(p.read_bytes()).hexdigest()
for n,h in files.items():assert H(Path(n))==h
def ck(p):
 for l in p.read_text().splitlines():
  h,n=l.split('  ',1);assert H(p.parent/n)==h
ck(P/'SOURCE.sha256')
for i in range(1,10):ck(P/f'stage-{i:03d}'/'STAGE-SOURCE.sha256')
seq=[set((P/f'stage-{i:03d}'/'expected-new.txt').read_text().splitlines()) for i in range(1,10)]
N=set.union(*seq[3:]);prior=set.union(*seq[:3])
assert len(N)==1167 and sum(map(len,seq[3:]))==1167
def term(p):return {x.split('\t')[0] for x in Path(p).read_text().splitlines() if x}
T0=term('jdirect-low-three-source-plan2039-v5/metadata/accepted-terminal-map.tsv')
T1=term('w1313-joint-selected-all15-inventory2039-v1/inventory/accepted-terminal-map.tsv')
inc={x.split('\t')[1]:x.split('\t')[2] for x in Path('w1313-joint-selected-all15-raw-compare2039-v1/generated-family-graph.log').read_text().splitlines() if x.startswith('NODE\t')}
for fname in list(files)[:2]:
 nodes={};edges=defaultdict(set)
 for l in Path(fname).read_text().splitlines():
  x=l.split('\t')
  if x[0]=='NODE':nodes[x[1]]=x[2:]
  if x[0]=='EDGE':edges[x[1]].add(x[2])
 norms={nodes[n][0] for n in N}
 assert len(norms)==1167
 assert not (N&T1 or norms&T1 or N&set(inc) or norms&set(inc.values()) or N&set(inc.values()) or norms&set(inc))
 def reach(root):
  D=set();q=[root]
  while q:
   n=q.pop()
   if n in D or n not in nodes:continue
   D.add(n);q+=list(edges[n]-D)
  return D
 root='FAReal1317.grid_span_13_13_30_94';D=reach(root)
 assert D&N==N and D&prior=={'RectangularH3.int_det_nonzero_of_mod'}
 print(fname, 'reachable selected',len(D),'new',len(D&N),'prior',D&prior)
 print('normalized',len(norms),'private',sum(n.startswith('_private.') for n in N),'kind',Counter(nodes[n][1] for n in N))
print('terminal map sizes',len(T0),len(T1),'additional',len(T1-T0),'all incidence name overlap zero')
~~~

Observed exact both raw and independent generated-family graph reach 1168 nodes: all1167 new and one prior stage001 theorem RectangularH3.int_det_nonzero_of_mod. No orphan declaration. 1044 theorem,123 def,941 private raw names,1167 normalized distinct. Old terminal map4144 current4791 +647, no intersection original/norm with r94 new. All15 independent incidence graph1560 selected names zero original/original, normalized/normalized and both cross name intersections. No justified reduction in count. Existing previous selected 002/003 imports already built, no proof replay. Only stage001 int_det_nonzero_of_mod reachable, but old exact runner requires consecutive prior stages; retain original runner rather than change import graph.

## Existing exact six-stage replay, no redundant new package
Original runner h3-dot-fa-graft2039/jdirect-low-three-selected-source2039-v1/replay_one_jdirect_low_selected_stage2039.py SHA c9239de945039bc36ce83e35c40b7d364acf32c14bdd7aab799358057524adc1. Exact phased preflight, strict/K graft, exact type/own names/independent typeK/raw identity, all input pin checks. Stage004 existing command jdirect-low-three-stage004-source2039-v1/STAGE004-PREFLIGHT-COMMAND.txt. All six stage source manifests and original provider OLean SHA checked read-only.

stage | new | roots | providers | original provider bytes | STAGE-SOURCE manifest SHA
004 |200|7|23|5750112|354f8c1b575c44addd1276c61cf0546e931e894392987bca7f6172e0f437934c
005 |200|28|7|5810720|d92ab16ccbbadfe00bc925509c106e82d384e1a6763eda5c9cfdc38a7396ca55
006 |200|20|3|6056632|f3cb7edf251717fa3d27f5abd1259e15be1f99db484e8e8e6b7b94962dbdd504
007 |200|48|2|4037920|d450824fa24852ce1aad514f60fba4fac7343e47d18516d02c6909b045e3da2d
008 |200|40|3|6056944|8c1a0af2dfd56f88b33fb7832933e6987ca90b9b907438a594877979990dc041
009 |167|1|3|4937584|092f3fa93df580760b71e3319d30640eacca04591fa308128aa732a41c2d89b2

Exact fixed inputs in preflight command:
- inventory provider-census.json SHA0d47db52e48b3903b922d86ab1334cc8e637c39b5b019087308a0c80b72ff496
- RAW-PREP.json SHA62e07273e66130c788bb85b6de1038d12b13fffa17c3134f6c6c260fbbfe7ad7; prep SOURCE.sha256 SHA073e543c9de6498cd2f215fc900936c45eb607c9d2e7600df0b1d5828949baf3
- TERMINAL-IDENTITY-REPORT.json SHA494cce62fde123f399a6dabead1de0387e4e203afff8f6308a62e0428a22cbdc; actual old literal terminals exact no mismatch
- graph SHA9ba0af125106c0ebb14884b582c33e165ab97cc80d2daef373d1a088901a7752
- prior-stages.json stage004 SHA5e4519c2f1d8f53f53e4b5e0538247409918c623a60789b2ce0e40397041ac4e.
Earlier 001,002 K240 corrected,003 actual, do not rerun. For each individually parent-authorized stage choose integer STAGE and exact manifest SHA. Keep current stricter disk gate1,677,722 KiB, cap6000 and runner RAM7,864,320 KiB (7.5GiB). No existing work dir allowed at preflight.

~~~bash
cd /workspace/scratch/2ad3bf610b58
R=$PWD; G=$R/h3-dot-fa-graft2039
S=$G/jdirect-low-three-selected-source2039-v1
P=$G/jdirect-low-three-raw-prep2039-v5
I=$G/jdirect-low-three-source-plan2039-v5/metadata/provider-census.json
T=$G/jdirect-low-three-terminal-identity2039-v1/TERMINAL-IDENTITY-REPORT.json
N=$G/jdirect-low-three-compare2039-v1/generated-family-graph.log
STAGE=4
printf -v Z '%03d' "$STAGE"
D=$G/jdirect-low-three-priority-stage-plan2039-v1/stage-$Z
W=$R/h3-dot-integration-verified/fa-jdirect-low-selected-stage$Z-2039-v1
# Stage4 exact prior; later stages replace Q/QSHA using new verified prior metadata below.
Q=$G/jdirect-low-three-stage004-source2039-v1/prior-stages.json
QSHA=5e4519c2f1d8f53f53e4b5e0538247409918c623a60789b2ce0e40397041ac4e
case "$STAGE" in
4) DSHA=354f8c1b575c44addd1276c61cf0546e931e894392987bca7f6172e0f437934c;;
5) DSHA=d92ab16ccbbadfe00bc925509c106e82d384e1a6763eda5c9cfdc38a7396ca55;;
6) DSHA=f3cb7edf251717fa3d27f5abd1259e15be1f99db484e8e8e6b7b94962dbdd504;;
7) DSHA=d450824fa24852ce1aad514f60fba4fac7343e47d18516d02c6909b045e3da2d;;
8) DSHA=8c1a0af2dfd56f88b33fb7832933e6987ca90b9b907438a594877979990dc041;;
9) DSHA=092f3fa93df580760b71e3319d30640eacca04591fa308128aa732a41c2d89b2;;
*) exit 20;;
esac
test "$(df -Pk "$R"|awk 'NR==2{print $4}')" -ge 1677722 || exit 2
printf '%s  %s\n' c9239de945039bc36ce83e35c40b7d364acf32c14bdd7aab799358057524adc1 "$S/replay_one_jdirect_low_selected_stage2039.py" | sha256sum -c -
python "$S/replay_one_jdirect_low_selected_stage2039.py" --workspace "$R" --phase preflight --work "$W" --stage "$STAGE" --series JDirectLow --cap-mib 6000 --inventory "$I" --inventory-sha256 0d47db52e48b3903b922d86ab1334cc8e637c39b5b019087308a0c80b72ff496 --prep "$P/RAW-PREP.json" --prep-sha256 62e07273e66130c788bb85b6de1038d12b13fffa17c3134f6c6c260fbbfe7ad7 --prep-manifest-sha256 073e543c9de6498cd2f215fc900936c45eb607c9d2e7600df0b1d5828949baf3 --identity "$T" --identity-sha256 494cce62fde123f399a6dabead1de0387e4e203afff8f6308a62e0428a22cbdc --graph "$N" --graph-sha256 9ba0af125106c0ebb14884b582c33e165ab97cc80d2daef373d1a088901a7752 --stage-source "$D" --stage-source-manifest-sha256 "$DSHA" --prior-stages "$Q" --prior-stages-sha256 "$QSHA" --authorization parent-approved-this-actual-phase
~~~
After actual preflight success (record exact PREFLIGHT-ACCEPTED.sha256 digest output/readback) separate approved graft:
~~~bash
test "$(df -Pk "$R"|awk 'NR==2{print $4}')" -ge 1677722 || exit 2
python "$S/replay_one_jdirect_low_selected_stage2039.py" --workspace "$R" --phase graft --work "$W" --stage "$STAGE" --series JDirectLow --cap-mib 6000 --prior-phase-manifest-sha256 "<actual preflight manifest SHA>" --authorization parent-approved-this-actual-phase
~~~
After strict/K actual success, separate exact type/own name/K/raw identity:
~~~bash
test "$(df -Pk "$R"|awk 'NR==2{print $4}')" -ge 1677722 || exit 2
python "$S/replay_one_jdirect_low_selected_stage2039.py" --workspace "$R" --phase audit --work "$W" --stage "$STAGE" --series JDirectLow --cap-mib 6000 --prior-phase-manifest-sha256 "<actual GRAFT-STRICT-K-ACCEPTED manifest SHA>" --authorization parent-approved-this-actual-phase
~~~
Require stage.status.txt all five exit0 fields and UNIFORM-STAGE-ACCEPTED.sha256 full manifest check. Preserve custody before next stage, but don't duplicate package already remote. If K times out after strict pass, do not invoke graft again; separate changed K-only recovery as historical stage002, only on approval. Do not run stages or phases in a blind loop.

For next stage5–9, new prior metadata only, after actual previous stage accepted (not ahead). The following script is source-only; parent may run in authorized writer with argument next integer stage. Use result Q/QSHA in above preflight; original stage004 list unchanged.
~~~python
from pathlib import Path
from hashlib import sha256
import json,sys
R=Path('/workspace/scratch/2ad3bf610b58');G=R/'h3-dot-fa-graft2039';I=R/'h3-dot-integration-verified'
H=lambda p:sha256(p.read_bytes()).hexdigest()
stage=int(sys.argv[1]);assert 5<=stage<=9
f=G/'jdirect-low-three-stage004-source2039-v1/prior-stages.json'
assert H(f)=='5e4519c2f1d8f53f53e4b5e0538247409918c623a60789b2ce0e40397041ac4e'
prior=json.loads(f.read_text());assert len(prior)==3
for i in range(4,stage):
 d=I/f'fa-jdirect-low-selected-stage{i:03d}-2039-v1';m=d/'UNIFORM-STAGE-ACCEPTED.sha256'
 for l in m.read_text().splitlines():
  h,n=l.split('  ',1);assert H(d/n)==h
 assert {'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}<=set((d/'stage.status.txt').read_text().splitlines())
 module=f'SelectedActualFAJDirectLowStage{i:03d}2039'
 assert (d/(module+'.olean')).exists()
 prior.append({'dir':str(d.relative_to(R)),'manifest':m.name,'manifest_sha256':H(m),'module':module})
p=G/f'jdirect-low-three-r94-stage{stage:03d}-prior2039-v1.json'
with p.open('x',encoding='utf-8') as h:json.dump(prior,h,indent=2)
print(p,H(p))
~~~
No duplicate original proof computation. Retain exact prior stage001–003 imports; old immutable runner checks prior count STAGE−1. 

## Eventual original selected paid bridge
After final stage009 actual, exact root FAReal1317.grid_span_13_13_30_94 is unconditional on actual selected GridSpan. Use accepted r96 consumer template h3-dot-integration-verified/fa1313-jdirect96-paid-2039-v1/FA1313JDirect96ActualPaid2039.lean SHA5212ba592accfbe178e74770288787fb6f7da7e83f7ea7aaa7a65be7e01d9b57 and TypeAudit SHA115ae40df55c86f47e6b658367150066521555544ce772b5c8e75b239202ac75. Change new module FA1313JDirect94ActualPaid2039, actual selected stage003→009, FACombo.grid_13_13_31_96→FAReal1317.grid_span_13_13_30_94, c31→30,r96→94 and lookup/cover/paid names. Actual cHigh 30. Accepted generic key and row cover preserves exact seven guards; no claim until new strict/K/type/K.

## Actual preflight readiness and disk-sparing audit (read-only follow-up)
The pinned stage004 prior-stages.json still matches SHA 5e4519c2f1d8f53f53e4b5e0538247409918c623a60789b2ce0e40397041ac4e. Rechecked every listed file in selected F (25 files), all 17 old terminal stage manifests, and all three prior selected manifests (25+30+25 files). All required previous strict/K/type/typeK/raw statuses actual exit0. Exact previous stage providers:
- SelectedActualFAJDirectLowStage0012039, manifest89b4ea29ba6c801023a6af3fba55230004f4e2516f67e5f46cba2627bc3fa965, object991454ae318e6c86df1adffa072d8e7c357d2b22e7d7235a0123d4422ec52994.
- SelectedActualFAJDirectLowStage0022039, directory fa-jdirect-low-selected-stage002-K240-recovery-2039-v2 (NOT historical failed K folder), manifest0432faea3a644ad5fc1a7ef6fb9b6397c8ab79d3a2874de36c38ea40e1681bb5, object1ad2bbc953d3c4fb2e9a5882ddc7cbc09ad31575c37fc1029da29b63c42d5bb5.
- SelectedActualFAJDirectLowStage0032039, manifest4702966d6340da7a805ca640847acbfef4aa7ab243e623821beb46b74e9b7a80, object3486dbe7f4e6c1fb990a1eb2da219e141b7fe6adea6da20c02d2bcd2026661d1.
Old terminal identity report 0 pending, 0 mismatches, 0 original conflicts. Reached DP29 A stage object b434b29282d73706adbbb983e18db2eb8a3ae19ac678f7ed50c582dad674ca0b and terminal map23cceb632d1a9d99e73ed1018571cbc28ea077c99aeb7159686623f18b57fa34. Original stage004 actual import preflight still required; no Lean invocation has occurred in this audit.

Disk at initial follow-up 1,696,252 KiB free, then 1,694,384 after other work. Exact same archive exists as assembled root cache (inode1063134, nlink1, 93,197,383 bytes, 182,032 allocated 512 B blocks), retained library input (inode131088, nlink1, same bytes), and concatenated twelve retained local parts. All three actual independently read SHA95ddfe599bd2a83648435162b161f6880f8f2fab615c2f2341d22d2ae3715e59. RESTORE-MANIFEST-v1.json SHAc82bbcd8b5dc2f925e75c1200fbeeafa1db2b6588ff298a5e9bd89d6a8561825 and exact v25 index SHAc09eae7f0746bce1afc9f153d2847187945c50a7f062a6016c6396f8aba4e15a both have the same verified archive with immutable Git e09b5dffd4b693f7495189956f364337886bca68 and twelve remote runtime parts, and retained Library v0. materialize-locked-v3.py references retained library-inputs/H3_RuntimePatch65.zip, not assembled root cache. Current actual base/v/runtime/bin and n.so remain. Stage004–009 runner only consumes restored objects and original source pins. Parent approved removing ONLY assembled root cache after guarded actual equality. I have read-only permission and did not remove any file. Parent has exact guarded command and restoration recipe. 91,016 KiB expected freed, enough initial margin >100 MiB for six individually gated stages. Record actual receipt separately after root confirms. Keep all source, proof, archived raw, untouched retained parts and library input; no lowering of disk gate.

Optional immutable timeout/resource refinement BEFORE stage004 preflight: stage002 old K120 had a real timeout and recovered independent K240 elapsed120.605s; stage001 K55.797s, stage003 K36.019s but peak5,523,608 KiB, strict peak6,030,912 KiB. To avoid foreseeable K120 failure/recovery duplication, parent may create only one range-generalization of the already used stage003 K240 source, h3-dot-fa-graft2039/jdirect-low-three-stage003-K240-source2039-v2/replay_one_jdirect_low_stage003_K240_2039.py SHA5c781122d04476e77588b2deac5991358620cc54f8404c116a7486ad4df837bf (16,065 bytes). Exact source-only replacement once:
~~~python
old = "assert W.is_relative_to(R) and a.stage==3 and a.series=='JDirectLow' and a.cap_mib==6000"
new = "assert W.is_relative_to(R) and 4<=a.stage<=9 and a.series=='JDirectLow' and a.cap_mib==6000"
assert source.count(old)==1
source = source.replace(old,new)
~~~
Result exact 16,068 bytes SHA86c6bfa51fa21116c1bf91439337d5134adb5e2b15ad9508161df1904f2dcc99; Python syntax compile of in-memory result passed. Retains same strict180s, independent K240s, original proof/source names, type+raw audit, locked RAM gate, internal stronger disk 1.6 GiB each subphase. No stage004 preflight using old config before choosing K240 variant; RUN-PLAN exact timeout fields must match same immutable runner throughout. Parent informed, source-only no execution.

Actual post-removal independent read-only receipt: assembled root cache is absent, retained library ZIP and concatenated twelve local parts again independently SHA95ddfe599bd2a83648435162b161f6880f8f2fab615c2f2341d22d2ae3715e59. Restored base/v/runtime/bin/lean exists executable (9,024 B) and base/v/runtime/n.so exists (103,152 B). Free disk observed 1,771,612 KiB immediately post-removal and 1,768,192 KiB after concurrent work, both above 1,677,722 KiB gate. No exact free delta attribution due other active writes. No agent-side file deletion or Lean run. Restoration command if historical path needed: in h3-dot-base-recovery, copy retained library input to assembled root path and sha256sum against pinned digest, or concatenate the retained exact twelve parts; never delete library input or parts. Original R94 raw/census/providers and prior manifests remain necessary and untouched.
