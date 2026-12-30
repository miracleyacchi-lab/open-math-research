from pathlib import Path
import json, hashlib
R=Path('.'); P=R/'h3-dot-fa-window'; D=R/'h3-dot-fa-lead'; W=R/'h3-dot-fb-lead'
pins={P/'FA-Packet34-format-owners.json':'db201715a8c32ef5a6e112737ccd5374e0543109b2001245e270f78757f2503f',P/'FA-Packet34-unique-plans.json':'efa4f62840b99c2bc69a6551be4236d7bb6880edd20ccdf7c3280cbc0dbd19d7',P/'FA-CompactReceiverMaxArm-1451.json':'cbc3fe484b549f86ff107a4fa198818c3affa3432649e36892372cbed4d055e0',P/'FA-OtherShift-compact-owners-869.json':'08979eb807ef19b68a6ec86aeac4bb7ea9a7cca20219a2cb24882b39552692dc',P/'FA-OtherShift-unique-plans.json':'128bbfa0143ffe9cf76e23bfd3aab429f2204051d0f64061b22af0d83b12f684',D/'FA-S2DirectCompact-rows.json':'e8aa57f1a17b12b7baa471535999af31ea08bebae0be68403fd1a603c3c23382',D/'FA-S2DirectCompact-plans.json':'fc4684cf038fb8edb93d2bc16670e8ebf168134fea8b8bb0ec74ec5600415939'}
def sha(z):return hashlib.sha256(z).hexdigest()
data={}
for p,h in pins.items():
 raw=p.read_bytes();assert sha(raw)==h;data[p.name]=json.loads(raw)
def arr(v):return '#['+','.join(map(str,v))+']'
def inv(S):
 out=[len(S)]*(max(S,default=-1)+1)
 for u,z in enumerate(S):out[z]=u
 return out
batches=[('OtherShift155157','869',[23,24],[155,157]),('Scalar164165','1451',[27,28],[164,165]),('Scalar167170','1451',[29,30],[167,170]),('Scalar171173','1451',[31,32],[171,173]),('Direct174175','809',[37,38],[174,175]),('Direct177180','809',[39,40],[177,180])]
root='RectangularH3.FA2039S.ScalarPacketTable2039'; ledger=[]
for name,fam,indices,expected in batches:
 if fam=='869': rows=data['FA-OtherShift-compact-owners-869.json'];plans=data['FA-OtherShift-unique-plans.json']
 elif fam=='1451': rows=data['FA-Packet34-format-owners.json'];plans=data['FA-Packet34-unique-plans.json']
 else: rows=data['FA-S2DirectCompact-rows.json'];plans=data['FA-S2DirectCompact-plans.json']
 chunk=[dict(rows[i]) for i in indices]
 if fam=='1451':
  for i,x in zip(indices,chunk):
   z=data['FA-CompactReceiverMaxArm-1451.json'][i];assert all(x[k]==z[k] for k in ('a','b','c','r'));x['maxArm']=z['maxArm'];x['s']=2
 assert [x['r'] for x in chunk]==expected and all(x['a']==13 and x['b']==22 and len(x['plans'])==len(x['maxArm'])==13 for x in chunk)
 direct=fam=='809'; assert not direct or all(x['mode']=='ordinary' for x in chunk)
 def ids(x):return x['plans'] if direct else [j[0] for j in x['plans']]
 donorIDs=list(dict.fromkeys(j for x in chunk for j in ids(x)));remap={j:i for i,j in enumerate(donorIDs)}
 def donor(z):
  if direct:
   d,M,groups=z;return f'⟨{d},{M},'+arr('⟨'+','.join(map(str,g[:4]))+','+arr(g[4])+','+arr(g[5])+'⟩' for g in groups)+'⟩'
  d,M,ea,eb,y,A,B,p,q,mask=z;return '⟨'+','.join([str(d),str(M),arr(A),arr(B),str(p),str(q),str(mask)])+'⟩'
 def row(x):return '⟨'+','.join([*(str(x[k]) for k in ('a','b','c','r','s')),arr(remap[j] for j in ids(x)),arr(x['maxArm'])])+'⟩'
 def inverse(x):
  gs=[plans[j][2] for j in ids(x)]; return '⟨'+arr(arr(arr(inv(g[4])) for g in G) for G in gs)+','+arr(arr(arr(inv(g[5])) for g in G) for G in gs)+'⟩'
 module='FASelected1322'+name+'PaidV1_2039'; ns='FA1322'+name+'2039'; table=root+('.DirectTable' if direct else '')
 imp='SelectedActualFADirectFastDeltaStage0012039' if direct else 'SelectedActualFAFastAggregateStage0012039'
 S=f'''import {imp}
import FinitePostDPGenericGridProducer2039
namespace RectangularH3.DotFiniteNarrow2039.{ns}
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
abbrev RType := {root}.Row
noncomputable def donors : Array {table}.Donor := {arr(donor(plans[i]) for i in donorIDs)}
noncomputable def rows : Array RType := {arr(row(x) for x in chunk)}
noncomputable def rowAt2039 (i : Fin 2) : RType := rows[i.val]'(by change i.val < 2; omega)
'''
 if direct:S+=f'''noncomputable def inverses : Array {table}.InverseSeats := {arr(inverse(x) for x in chunk)}
noncomputable def inverseAt2039 (i : Fin 2) : {table}.InverseSeats := inverses[i.val]'(by change i.val < 2; omega)
'''
 ex=' (inverseAt2039 i)' if direct else ''; prod='grid_of_direct_row' if direct else 'grid_of_scalar_row'
 S+=f'''noncomputable def key2039 : GridProducerKey2039 RType := ⟨{root}.Row.a,{root}.Row.b,{root}.Row.c,{root}.Row.r⟩
noncomputable def valid2039 (F : RType) : Prop := {table}.Row.valid donors F
theorem allFastChecked2039 : ∀ i : Fin 2, {table}.Row.fastCheck donors (rowAt2039 i){ex}=true := by decide +kernel
theorem allOldValid2039 : ∀ i : Fin 2, valid2039 (rowAt2039 i) := fun i=>{table}.Row.fastCheck_sound donors (rowAt2039 i){ex} (allFastChecked2039 i)
def lookup2039 (x : RankRow2039) : Option (Fin 2) :=
  if x.a=13 ∧ x.b=22 ∧ x.r={expected[0]} then some ⟨0,by decide⟩ else
  if x.a=13 ∧ x.b=22 ∧ x.r={expected[1]} then some ⟨1,by decide⟩ else none
noncomputable def paidRecord2039 : GridPaidSoundChecker2039 PostDPFA2039 :=
  gridProducerRosterPaidRecord2039 key2039 valid2039 ({table}.{prod} donors) rowAt2039 lookup2039 allOldValid2039
#print axioms donors
#print axioms rows
'''
 if direct:S+='#print axioms inverses\n'
 S+='#print axioms allFastChecked2039\n#print axioms allOldValid2039\n#print axioms paidRecord2039\n'+f'end RectangularH3.DotFiniteNarrow2039.{ns}\n'
 T=f'''import {module}
open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039.{ns}
noncomputable example : GridPaidSoundChecker2039 PostDPFA2039 := paidRecord2039
#check @allFastChecked2039
#check @allOldValid2039
#check @paidRecord2039
#print axioms allFastChecked2039
#print axioms allOldValid2039
#print axioms paidRecord2039
'''
 for m,s in [(module,S),(module+'Type',T)]:
  with (W/(m+'.lean')).open('x',encoding='utf-8') as h:h.write(s)
 ledger.append(dict(module=module,family=fam,original_indices=indices,keys=[{k:x[k] for k in ('a','b','c','r','s')} for x in chunk],donorIDs=donorIDs,remap=remap,source_sha=sha(S.encode()),type_sha=sha(T.encode())))
with (W/'FA1322-Compact12-source-manifest-v1.json').open('x',encoding='utf-8') as h:json.dump(dict(status='SOURCE ONLY no Lean evaluation',pins={str(p):s for p,s in pins.items()},batches=ledger),h,indent=2)
