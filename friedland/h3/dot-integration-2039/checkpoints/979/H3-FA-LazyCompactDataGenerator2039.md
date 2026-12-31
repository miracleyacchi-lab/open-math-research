# FA lazy compact candidate source generator 2039 (source only)

Depends on source-only FALazyProducer2039 and FALazyWidthDispatch2039 from /agent_notes/H3-FA-LazyPaidAndDispatch2039.md. Verify those generic theorem modules first in separately approved strict/K/type/K. This generator writes source only. It repeats no candidate search, rank computation, matrix product or actual theorem replay. Its donor encoding is exactly the previously used build_compact_scalar_bool_shards_v2_2039.py SHA202efc3d0807f894bca3f47258450f583538320a0d784a767d785fc68686a245 and generate_fa1322_compact12_exact2039.py SHA622ac330d8c643126c1cd9fde44cf2700f4d9ed0ffed651e71ce22bc6d3aea94 (including exact inverseSeats construction).

Read-only metadata audit: 3505 pairwise distinct keys from 1451+869+329+41+809+6; 8587 DP witness keys (8586+one extra cycle), disjoint. All 12092 original keys are inside the exact necessary endpoint envelope and have c equal to the original min formula for cHigh. This is metadata only, NO true membership or checker-positive count. Every positive is proved only through the original fast check and accepted soundness. The 809 direct rows include 787 ordinary and 22 signed-flex: the actual DirectTable checker decides whether any supplied data suffices; there is no signed-to-Nat assumption.

## New complete Python source generator
Save as h3-dot-fb-lead/generate_fa_lazy_width_data_v1_2039.py in authorized parent environment. Run source-only for a=13 pilot or chosen a. All output dirs are new and exclusive. Do not run all widths Lean. 
~~~python
from pathlib import Path
from hashlib import sha256
import argparse,json,csv,io
W=Path(__file__).resolve().parent
R=W.parent; C=R/'h3-dot-fa-window'; L=R/'h3-dot-fa-lead'
H=lambda p:sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser()
ap.add_argument('--a',type=int,action='append',choices=list(range(13,25)),required=True)
ap.add_argument('--source-only',action='store_true',required=True)
ns=ap.parse_args(); aa=sorted(set(ns.a))
assert len(aa)==len(ns.a)
pins={
 C/'FA-Packet34-format-owners.json':'db201715a8c32ef5a6e112737ccd5374e0543109b2001245e270f78757f2503f',
 C/'FA-Packet34-unique-plans.json':'efa4f62840b99c2bc69a6551be4236d7bb6880edd20ccdf7c3280cbc0dbd19d7',
 C/'FA-CompactReceiverMaxArm-1451.json':'cbc3fe484b549f86ff107a4fa198818c3affa3432649e36892372cbed4d055e0',
 C/'FA-OtherShift-compact-owners-869.json':'08979eb807ef19b68a6ec86aeac4bb7ea9a7cca20219a2cb24882b39552692dc',
 C/'FA-OtherShift-unique-plans.json':'128bbfa0143ffe9cf76e23bfd3aab429f2204051d0f64061b22af0d83b12f684',
 L/'FA-ThreeColorRepartition-owners.json':'be4c319668b0ccf43b8a07e4cbafb2664f7a8838c247dcfa55601c29a2af2801',
 L/'FA-ThreeColorRepartition-unique-plans.json':'7660c13e51c0f2e6456a998e828feca6a089c64f941abf82fd9d88bc9b90640f',
 L/'FA-SignedHallTwoColor-owners.json':'2dbf2b9840e418b71a837bf3d8dc5161943a065a061a886bb987299edfb21181',
 L/'FA-SignedHallTwoColor-unique-plans.json':'2754be5d20df290218dbeac048f1cd2f62f709e94e6c84160658bd687ec7b213',
 L/'FA-S2DirectCompact-rows.json':'e8aa57f1a17b12b7baa471535999af31ea08bebae0be68403fd1a603c3c23382',
 L/'FA-S2DirectCompact-plans.json':'fc4684cf038fb8edb93d2bc16670e8ebf168134fea8b8bb0ec74ec5600415939',
 L/'FA-ColorSixProbe-rows.json':'4e479c61cdaeff9d940b12ddb0d4933de2cf5d60154b70c011ca4f68511b92da',
 L/'FA-ColorSixProbe-plans.json':'e9deb0d8689002aeff0930d57ffef3102d9e50db08c1392d84ff69c97d49570b',
 C/'FA-DP29-positive.tsv':'4a05ef984ca9641262f1d39165f9f9470bac78225a6e74d66d91f0f16229e2ea',
 C/'FA-DP29-exact-cycle-500-10081-positive.tsv':'1eeb55cce595ebc5a748a5f131aa6c4da9a3930e8a598e891c801863592642ff',
 L/'build_compact_scalar_bool_shards_v2_2039.py':'202efc3d0807f894bca3f47258450f583538320a0d784a767d785fc68686a245',
 W/'generate_fa1322_compact12_exact2039.py':'622ac330d8c643126c1cd9fde44cf2700f4d9ed0ffed651e71ce22bc6d3aea94',
}
for p,h in pins.items():assert H(p)==h,(p,H(p),h)
def load(p):return json.loads(p.read_text())
F={
 '1451': (C/'FA-Packet34-format-owners.json',C/'FA-Packet34-unique-plans.json','scalar'),
 '869': (C/'FA-OtherShift-compact-owners-869.json',C/'FA-OtherShift-unique-plans.json','scalar'),
 '329': (L/'FA-ThreeColorRepartition-owners.json',L/'FA-ThreeColorRepartition-unique-plans.json','group'),
 '41': (L/'FA-SignedHallTwoColor-owners.json',L/'FA-SignedHallTwoColor-unique-plans.json','group'),
 '809': (L/'FA-S2DirectCompact-rows.json',L/'FA-S2DirectCompact-plans.json','direct'),
 '6': (L/'FA-ColorSixProbe-rows.json',L/'FA-ColorSixProbe-plans.json','color')
}
def key(x): return tuple(x[k] for k in ('a','b','c','r'))
def check_endpoint(a,b,c,r):
 E=a*b-r
 assert 13<=a<=24 and a<=b<=64 and a*b//2+1<=r<=min(931,a*b-3*b-1)
 assert c==min((a-1)*(b-1)-1,r*(a+b-2)//E)
def ids(x,kind):return [v[0] for v in x['plans']] if kind=='scalar' else x['plans']
def arr(v):return '#['+','.join(map(str,v))+']'
def inv(S):
 out=[len(S)]*(max(S,default=-1)+1)
 for u,z in enumerate(S):out[z]=u
 return out
def enc(z,kind):
 if kind=='scalar':
  d,M,ea,eb,y,A,B,p,q,mask=z
  return '⟨'+','.join([str(d),str(M),arr(A),arr(B),str(p),str(q),str(mask)])+'⟩'
 d,M,groups=z
 if kind=='group':
  gs=arr('⟨'+','.join(map(str,g))+'⟩' for g in groups)
 elif kind=='direct':
  gs=arr('⟨'+','.join(map(str,g[:4]))+','+arr(g[4])+','+arr(g[5])+'⟩' for g in groups)
 else:
  assert kind=='color'
  gs=arr('⟨'+','.join(map(str,g[:3]))+','+arr(g[3])+'⟩' for g in groups)
 return f'⟨{d},{M},{gs}⟩'
def inverse(x,plans):
 Gs=[plans[j][2] for j in ids(x,'direct')]
 return '⟨'+arr(arr(arr(inv(g[4])) for g in G) for G in Gs)+','+arr(arr(arr(inv(g[5])) for g in G) for G in Gs)+'⟩'
def slots(a,rows,encode,zero):
 B=[]
 for b in range(a,65):
  rr=[(i,x) for i,x in enumerate(rows) if x['b']==b]
  low=a*b//2+1
  X=[zero]*(max((x['r']-low for i,x in rr),default=-1)+1)
  for i,x in rr:
   p=x['r']-low; assert 0<=p<len(X) and X[p]==zero
   X[p]=encode(i,x)
  B.append(arr(X))
 return arr(B)

maxrows=load(C/'FA-CompactReceiverMaxArm-1451.json')
maxby={key(x):x['maxArm'] for x in maxrows}
assert len(maxby)==1451
families={};seen=set()
for label,(rp,pp,kind) in F.items():
 rows=load(rp);plans=load(pp);assert len(rows)==int(label)
 if label=='1451':
  for x in rows:x['s']=2;x['maxArm']=maxby[key(x)]
 for x in rows:
  a,b,c,r=key(x);check_endpoint(a,b,c,r)
  assert (a,b,r) not in seen;seen.add((a,b,r))
  assert len(x['plans'])==a and len(x['maxArm'])==a
  assert all(0<=j<len(plans) for j in ids(x,kind))
 families[label]=(rows,plans,kind)
assert len(seen)==3505
dq=[]
for p in [C/'FA-DP29-positive.tsv',C/'FA-DP29-exact-cycle-500-10081-positive.tsv']:
 for x in csv.DictReader(io.StringIO(p.read_text()),delimiter='\t'):
  row={'a':int(x['a']),'b':int(x['b']),'c':int(x['cHigh']),'r':int(x['r']),'k':int(x['k']),'w':int(x['w'])}
  a,b,c,r=key(row);check_endpoint(a,b,c,r)
  assert 2<=row['k']<=4 and (a,b,r) not in seen;seen.add((a,b,r));dq.append(row)
assert len(dq)==8587 and len(seen)==12092
root='RectangularH3.FA2039S.ScalarPacketTable2039'
for a in aa:
 D=W/f'fa-lazy-data-a{a:02d}-v1-2039';assert not D.exists(),D
for a in aa:
 D=W/f'fa-lazy-data-a{a:02d}-v1-2039';D.mkdir()
 outputs={};dataModules=[];card={}
 def emit(mod,s):
  p=D/(mod+'.lean')
  with p.open('x',encoding='utf-8') as h:h.write(s)
  outputs[p.name]=H(p)
 for label,(rows,plans,kind) in families.items():
  chosen=[(i,x) for i,x in enumerate(rows) if x['a']==a];card[label]=len(chosen)
  if not chosen:continue
  rr=[x for _,x in chosen]
  donorIDs=list(dict.fromkeys(j for x in rr for j in ids(x,kind)));remap={j:i for i,j in enumerate(donorIDs)}
  table=root+({'scalar':'','group':'.GroupTable','direct':'.DirectTable','color':'.ColorTable'}[kind])
  mod=f'FALazyData{label}A{a:02d}V1_2039';dataModules.append(mod)
  rowText=arr('⟨'+','.join([*(str(x[k]) for k in ('a','b','c','r','s')),arr(remap[j] for j in ids(x,kind)),arr(x['maxArm'])])+'⟩' for x in rr)
  s=f'''import FALazyProducer2039
open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
namespace {mod}
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
noncomputable def donors : Array {table}.Donor := {arr(enc(plans[j],kind) for j in donorIDs)}
noncomputable def rows : Array FALazyRow2039 := {rowText}
def index : Array (Array Nat) := {slots(a,rr,lambda i,x:str(i+1),'0')}
'''
  if kind=='direct':
   s+=f'noncomputable def inverses : Array {table}.InverseSeats := {arr(inverse(x,plans) for x in rr)}\n'
   lookup=f'(faLazyDirectLookup2039 {a} index rows inverses)'
  else:lookup=f'(faLazyLookup2039 {a} index rows)'
  producer={'scalar':'faLazyScalarPaid2039','group':'faLazyGroupPaid2039','direct':'faLazyDirectPaid2039','color':'faLazyColorPaid2039'}[kind]
  s+=f'''noncomputable def paid : GridPaidSoundChecker2039 PostDPFA2039 := {producer} donors {lookup}
#print axioms paid
end {mod}
'''
  emit(mod,s)
  emit(mod+'Type',f'''import {mod}
open RectangularH3.DotFiniteNarrow2039
noncomputable example : GridPaidSoundChecker2039 PostDPFA2039 := {mod}.paid
#check @{mod}.paid
#print axioms {mod}.paid
''')
  # No #eval or all_valid.
 dpr=[x for x in dq if x['a']==a];card['DP']=len(dpr)
 dpmod=f'FALazyDPDataA{a:02d}V1_2039'
 emit(dpmod,f'''import FALazyProducer2039
open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
namespace {dpmod}
def slots : Array (Array (Nat × Nat)) := {slots(a,dpr,lambda i,x:f"({x['k']},{x['w']})","(0,0)")}
def dp : ExecutableDPWitness2039 := faLazyDP2039 {a} slots
#print axioms dp
end {dpmod}
''')
 emit(dpmod+'Type',f'''import {dpmod}
open RectangularH3.DotFiniteCoverage2039
example : ExecutableDPWitness2039 := {dpmod}.dp
#check @{dpmod}.dp
#print axioms {dpmod}.dp
''')
 mod=f'FALazyDataA{a:02d}V1_2039'
 s='import FALazyWidthDispatch2039\nimport '+dpmod+'\n'+''.join(f'import {q}\n' for q in dataModules)
 s+=f'''open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
namespace {mod}
noncomputable def config (known : List (GridPaidSoundChecker2039 PostDPFA2039))
    (more : List (OldSoundChecker2039 PostDPFA2039)) : FALazyChecks2039 :=
  ⟨known,more,[{','.join(q+'.paid' for q in dataModules)}],{dpmod}.dp⟩
#print axioms config
end {mod}
'''
 emit(mod,s)
 emit(mod+'Type',f'''import {mod}
open RectangularH3.DotFiniteNarrow2039
#check @{mod}.config
#print axioms {mod}.config
''')
 p=D/'manifest.json'
 with p.open('x',encoding='utf-8') as h:json.dump(dict(
  status='SOURCE ONLY; original donor plan candidates; no row check, rank or Lean',
  a=a,counts=card,pins={str(p.relative_to(R)):v for p,v in pins.items()},
  generatorSHA=H(Path(__file__).resolve()),outputs=outputs),h,indent=2)
 print(a,card,len(outputs),H(p))
~~~

Metadata: all 3505 distinct candidate row keys and 8587 DP29 witness keys passed the literal necessary rank bound and cHigh consistency on read-only inspection. This is not evidence that the actual arithmetic or geometry succeeds. Soundness comes only from existing actual theorem fields and future exact positive checks.

## How to use generated sources (after actual adapter PASS)

Parent selects one a (pilot: --a 13 --source-only) and verifies generated data declarations/independent exact type/K, NOT all_valid. These modules only supply arrays, source candidate lookup and proof-valued checker records. The final source FALazyDataA13V1_2039.config combines its six source family records and original DP witness lookup. It takes existing checked records and extra old checks as actual input values. To avoid repeating previous accepted checks, put actual known width records, rank band records and individual paid keys into known (including W13×22, W13×21 once accepted, actual W13×13 and W13×14 known bands). Only the actual sound proof fields may be used. Do not add a raw numerical assertion.

For one new width a,b:
~~~lean
-- in actual appropriately imported proof module, C is the concrete lazy config
theorem checked : faLazyWidthCheck2039 C a b=true := by
  decide +kernel
noncomputable def widthProof : WidthBoxProof2039 PostDPFA2039 :=
  faLazyWidthRecord2039 C a b checked
~~~
If a complete width check is false, the exact uncovered-by-chosen-checker labels can be exposed with small literal rank subbands, not true residual membership. In a bounded slot check rank bands separately using faLazyRowSound2039 and the same config, then reuse RankBandProof2039 and original box193A_of_rankBandMetadata2039. Existing complete widths and old rank bands become faPriorWidthPaid2039 / faPriorBandPaid2039. No need to run whole width or all_valid again. 

For all widths, define casesAt using per-a configs, original known record lookup, and actual old/paid check lists. The already source-drafted faLazyFullCheck2039 covers precisely 13≤a≤24, a≤b≤64 and the original rank interval. Use only one bounded local check at a time; preferred end aggregation is actual postFA_box_from_widthBoxProofMetadata2039 with all WidthBoxProof records and exact metadata. faLazyTrim2039 gives an exact equivalence for any selected sound checker set even before full coverage, without claiming negative checker results are actual residuals. The current official width13×22 and additional accepted 13×21 cut remain preserved, not replayed.

## Exact full-source dispatcher after all twelve per-a data sources exist

Source-only creator below reads/validates each preceding manifest and emits one immutable aggregator and type audit in h3-dot-fb-lead. It does not execute Lean or compile any data. Actual full proof remains conditional on exact positive checker result. Prefer bounded individual width record aggregation through accepted postFA_box_from_widthBoxProofMetadata2039 rather than monolithic all. The same aggregate exposes the original necessary range and unresolved-by-selected-checker labels for any requested width, not true residual membership.

~~~python
from pathlib import Path
from hashlib import sha256
import json
W=Path(__file__).resolve().parent;H=lambda p:sha256(p.read_bytes()).hexdigest()
mods=[];pins={}
for a in range(13,25):
 d=W/f'fa-lazy-data-a{a:02d}-v1-2039'
 mf=d/'manifest.json';M=json.loads(mf.read_text());assert M['a']==a
 for f,h in M['outputs'].items():assert H(d/f)==h,(d,f)
 mod=f'FALazyDataA{a:02d}V1_2039';assert mod+'.lean' in M['outputs']
 mods.append(mod);pins[str(mf.relative_to(W))]=H(mf)
module='FALazyAllWidthsDataV1_2039'
s=''.join(f'import {m}\n' for m in mods)+'''open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteCoverage2039
namespace RectangularH3.DotFiniteNarrow2039
noncomputable def faLazyAllData2039
    (known : Nat→Nat→List (GridPaidSoundChecker2039 PostDPFA2039))
    (more : Nat→Nat→List (OldSoundChecker2039 PostDPFA2039))
    (a b : Nat) : FALazyChecks2039 :=
  match a with
'''
s+=''.join(f'  | {a} => {m}.config (known a b) (more a b)\n' for a,m in zip(range(13,25),mods))
s+='''  | _ => ⟨known a b,more a b,[],fun _=>none⟩

noncomputable def faLazyAllDataCheck2039
    (known : Nat→Nat→List (GridPaidSoundChecker2039 PostDPFA2039))
    (more : Nat→Nat→List (OldSoundChecker2039 PostDPFA2039)) : Bool :=
  faLazyFullCheck2039 (faLazyAllData2039 known more)

theorem faLazyAllDataSound2039
    (known : Nat→Nat→List (GridPaidSoundChecker2039 PostDPFA2039))
    (more : Nat→Nat→List (OldSoundChecker2039 PostDPFA2039))
    (ok : faLazyAllDataCheck2039 known more=true) : Box193 PostDPFA2039 :=
  faLazyFullSound2039 (faLazyAllData2039 known more) ok

noncomputable def faLazyAllDataUncovered2039
    (known : Nat→Nat→List (GridPaidSoundChecker2039 PostDPFA2039))
    (more : Nat→Nat→List (OldSoundChecker2039 PostDPFA2039))
    (a b : Nat) : List Nat := faLazyUncoveredRanks2039 (faLazyAllData2039 known more a b) a b

#print axioms faLazyAllData2039
#print axioms faLazyAllDataSound2039
#print axioms faLazyAllDataUncovered2039
end RectangularH3.DotFiniteNarrow2039
'''
t=f'''import {module}
open RectangularH3.DotFiniteNarrow2039
#check @faLazyAllData2039
#check @faLazyAllDataSound2039
#check @faLazyAllDataUncovered2039
#print axioms faLazyAllData2039
#print axioms faLazyAllDataSound2039
#print axioms faLazyAllDataUncovered2039
'''
outputs={module+'.lean':s,module+'Type.lean':t}
for f in [*outputs,'FALazyAllWidthsDataV1-manifest2039.json']:assert not (W/f).exists(),f
for f,src in outputs.items():
 with (W/f).open('x',encoding='utf-8') as g:g.write(src)
with (W/'FALazyAllWidthsDataV1-manifest2039.json').open('x',encoding='utf-8') as g:json.dump({'status':'SOURCE ONLY','perA':pins,'outputs':{f:H(W/f) for f in outputs}},g,indent=2)
~~~

Do not fabricate actual prior records. Select known for each width from already actual WidthBoxProof/RankBandProof/paid checkers (checks only metadata). Supply existing proven old checkers, not reconstructed approximations, as more. All exact original current guards remain inside faLazyRowSound2039.
