#!/usr/bin/env python3
"""Generate exact finite source for the fixed full owner/seat JSON.
No geometric lemma, no new donor search; all table checks by decide+kernel.
"""
from pathlib import Path
import json,hashlib
P=Path(__file__).resolve().parent
src=P/'FA-FullPacketSeat-13-13-35-101.json'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='b2cef26665ee904ae8fb5c376d5597737266f0bbb19ed11afa6fa31a53bd69ea'
X=json.loads(src.read_text());a=X['a'];b=X['b'];c=X['c'];r=X['r'];assert (a,b,c,r)==(13,13,35,101)
O=X['owners'];R=X['receivers']
out=[]
def add(st):out.append(st+'\n')
def lit(v):return '#['+', '.join(map(lit,v))+']' if isinstance(v,list) else str(v)
def arr(name,data,depth):
 add(f'def {name}Data : '+('Array ('*(depth-1))+'Array Nat'+')'*(depth-1)+' := '+lit(data))
add('''import Packet34Arms2039
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
abbrev Owner := Fin 13
abbrev Label := Fin 101''')
for name,data in [('M',[o['M']for o in O]),('d',[o['d']for o in O]),('start',[o['start']for o in O]),
 ('ng',[len(o['groups'])for o in O]),('N',[x['N']for x in R]),('K',[x['K']for x in R]),
 ('ell',[x['ell']for x in R]),('Z',[x['Z']for x in R]),('Xgap',[x['X']for x in R])]:
 arr(name,data,1);add(f'def {name} (i:Owner):Nat := {name}Data[i.val]!')
# Group arrays are native owner-specific lists, no invented padding marks.
for name,fn in [('p',lambda g:g['length']),('main',lambda g:g['k']),('tail',lambda g:g['q']),('mask',lambda g:g['mask']),('gstart',lambda g:g['ownerPositions'][0]),('sentA',lambda g:sum(g['armsA'])),('sentB',lambda g:sum(g['armsB']))]:
 arr(name,[[fn(g)for g in o['groups']]for o in O],2)
 add(f'def {name} (i:Owner)(j:Fin (ng i)):Nat := {name}Data[i.val]![j.val]!')
for name in ['armsA','armsB']:
 arr(name,[[g[name]for g in o['groups']]for o in O],3)
 add(f'def {name} (i:Owner)(j:Fin (ng i))(v:Fin (p i j)):Nat := {name}Data[i.val]![j.val]![v.val]!')
add('''
def prev (i:Owner):Owner := ⟨(i.val+12)%13,by omega⟩
def next (i:Owner):Owner := ⟨(i.val+1)%13,by omega⟩
def next2 (i:Owner):Owner := ⟨(i.val+2)%13,by omega⟩
def next3 (i:Owner):Owner := ⟨(i.val+3)%13,by omega⟩

theorem owner_formula : ∀ i:Owner, M i=((i.val+1)*101/13)-(i.val*101/13) := by decide +kernel
theorem degree_formula : ∀ i:Owner, d i=M i+M (next i)-13 := by decide +kernel
theorem receiver_formula : ∀ g:Owner,
    K g=13-M g ∧ ell g=35-13-d (prev g) ∧ N g=101-13-d (prev g) ∧
      Xgap g=K g*ell g-N g := by decide +kernel
theorem owner_mass : (∑ i:Owner,M i)=101 := by decide +kernel

theorem labelBound : ∀ (i:Owner)(v:Fin (M i)), start i+v.val<101 := by decide +kernel
def ownerLabelFn (x:Σ i:Owner,Fin (M i)):Label :=
  ⟨start x.1+x.2.val,labelBound x.1 x.2⟩
theorem ownerLabel_inj : Function.Injective ownerLabelFn := by
  have h:∀ x y:Σ i:Owner,Fin (M i),ownerLabelFn x=ownerLabelFn y→x=y := by decide +kernel
  exact fun _ _ hxy=>h _ _ hxy
def ownerLabel : (Σ i:Owner,Fin (M i))↪Label := ⟨ownerLabelFn,ownerLabel_inj⟩
theorem ownerLabel_surj : Function.Surjective ownerLabelFn := by
  have h:∀ y:Label,∃ x:Σ i:Owner,Fin (M i), ownerLabelFn x=y := by decide +kernel
  exact h

theorem groupMass : ∀i:Owner,(∑ j:Fin (ng i),p i j)=M i := by decide +kernel
theorem groupParameters : ∀ (i:Owner)(j:Fin (ng i)),
    d i+1≤main i j ∧ tail i j≤d i ∧ main i j+tail i j=p i j ∧
    mask i j<2^(d i+tail i j) := by decide +kernel
theorem groupPosBound : ∀ (i:Owner)(j:Fin (ng i))(v:Fin (p i j)),
    gstart i j+v.val<M i := by decide +kernel
def groupPos (i:Owner)(x:Σ j:Fin (ng i),Fin (p i j)):Fin (M i) :=
  ⟨gstart i x.1+x.2.val,groupPosBound i x.1 x.2⟩
theorem groupPos_inj (i:Owner) : Function.Injective (groupPos i) := by
  have h:∀ (i:Owner)(x y:Σ j:Fin (ng i),Fin (p i j)),groupPos i x=groupPos i y→x=y := by decide +kernel
  exact fun _ _ hxy=>h i _ _ hxy
def groupEmbedding (i:Owner) : (Σ j:Fin (ng i),Fin (p i j))↪Fin (M i) :=
  ⟨groupPos i,groupPos_inj i⟩

theorem groupPos_surj : ∀ i:Owner,Function.Surjective (groupPos i) := by
  have h:∀(i:Owner)(v:Fin (M i)),∃ x:Σ j:Fin (ng i),Fin (p i j),groupPos i x=v := by decide +kernel
  exact h

/-- Original V24 (56) and actual per-position arm split. -/
def armsFromMask (i:Owner)(j:Fin (ng i))(v:Fin (p i j)):Nat :=
  if v.val<main i j then slot34 (d i) (d i) 0 (mask i j) v.val
  else slot34 (d i) (tail i j) (d i) (mask i j) (v.val-main i j)
theorem armsMaskExact : ∀ (i:Owner)(j:Fin (ng i))(v:Fin (p i j)),
    armsB i j v=armsFromMask i j v ∧ armsA i j v+armsB i j v=d i := by decide +kernel
theorem groupSentExact : ∀ (i:Owner)(j:Fin (ng i)),
    (∑ v:Fin (p i j),armsA i j v)=sentA i j ∧
    (∑ v:Fin (p i j),armsB i j v)=sentB i j := by decide +kernel

abbrev OwnerGroup := Σ i:Owner,Fin (ng i)
def active (g:Owner)(x:OwnerGroup):Bool :=
  decide ((next2 x.1=g ∧ 0<sentA x.1 x.2) ∨
    (next3 x.1=g ∧ 0<sentB x.1 x.2))
abbrev ActiveGroup (g:Owner) := {x:OwnerGroup // active g x=true}
abbrev ReservedSite (g:Owner) := Σ x:ActiveGroup g,Fin (p x.val.1 x.val.2)

def reserveLabel (g:Owner)(x:ReservedSite g):Label :=
  ownerLabel ⟨x.1.val.1,groupEmbedding x.1.val.1 ⟨x.1.val.2,x.2⟩⟩
def sentAt (g:Owner)(x:ReservedSite g):Nat :=
  if next2 x.1.val.1=g then armsA x.1.val.1 x.1.val.2 x.2
  else armsB x.1.val.1 x.1.val.2 x.2

theorem reservedOwnerAway : ∀ (g:Owner)(x:ReservedSite g), x.1.val.1≠g ∧ x.1.val.1≠prev g := by decide +kernel
theorem reserve_inj (g:Owner) : Function.Injective (reserveLabel g) := by
  have h:∀ (g:Owner)(x y:ReservedSite g),reserveLabel g x=reserveLabel g y→x=y := by decide +kernel
  exact fun _ _ hxy=>h g _ _ hxy
def reserveEmbedding (g:Owner) : ReservedSite g↪Label := ⟨reserveLabel g,reserve_inj g⟩
''')
seat=[]
for rr in R:
 q=[[[0]*g['length']for g in o['groups']]for o in O]
 for z in rr['assignments']:q[z['owner']][z['group']]=z['assignment']
 seat.append(q)
arr('seat',seat,4)
arr('load',[[s['load']for s in rr['seats']]for rr in R],2)
arr('fill',[[s['filler']for s in rr['seats']]for rr in R],3)
add('''
def seatRaw (g:Owner)(x:ReservedSite g):Nat :=
  seatData[g.val]![x.1.val.1.val]![x.1.val.2.val]![x.2.val]!
theorem seatBound : ∀ (g:Owner)(x:ReservedSite g),seatRaw g x<ell g := by decide +kernel
def seat (g:Owner)(x:ReservedSite g):Fin (ell g) := ⟨seatRaw g x,seatBound g x⟩
theorem seatWithinGroup : ∀ (g:Owner)(x:ActiveGroup g)
    (u v:Fin (p x.val.1 x.val.2)),seat g ⟨x,u⟩=seat g ⟨x,v⟩→u=v := by decide +kernel
def seatEmbedding (g:Owner)(x:ActiveGroup g) : Fin (p x.val.1 x.val.2)↪Fin (ell g) :=
  ⟨fun u=>seat g ⟨x,u⟩,fun _ _ h=>seatWithinGroup g x _ _ h⟩

def loadLiteral (g:Owner)(s:Fin (ell g)):Nat := loadData[g.val]![s.val]!
def actualLoad (g:Owner)(s:Fin (ell g)):Nat :=
  ∑ x:ReservedSite g,if seat g x=s then 1+sentAt g x else 0

theorem actualLoad_eq : ∀(g:Owner)(s:Fin (ell g)),actualLoad g s=loadLiteral g s := by decide +kernel
theorem loadCap : ∀(g:Owner)(s:Fin (ell g)),loadLiteral g s≤K g := by decide +kernel
theorem actualSent : ∀g:Owner,(∑ x:ReservedSite g,sentAt g x)=Z g := by decide +kernel

abbrev FillerSite (g:Owner) := Σ s:Fin (ell g),Fin (K g-loadLiteral g s)
def fillRaw (g:Owner)(x:FillerSite g):Nat := fillData[g.val]![x.1.val]![x.2.val]!
theorem fillBound : ∀(g:Owner)(x:FillerSite g),fillRaw g x<101 := by decide +kernel
def fillLabel (g:Owner)(x:FillerSite g):Label := ⟨fillRaw g x,fillBound g x⟩

theorem fill_inj (g:Owner) : Function.Injective (fillLabel g) := by
  have h:∀(g:Owner)(x y:FillerSite g),fillLabel g x=fillLabel g y→x=y := by decide +kernel
  exact fun _ _ hxy=>h g _ _ hxy
def fillEmbedding (g:Owner) : FillerSite g↪Label := ⟨fillLabel g,fill_inj g⟩
theorem fillAwayCurrent : ∀(g:Owner)(x:FillerSite g)(v:Fin (M g)),
    fillLabel g x≠ownerLabel ⟨g,v⟩ := by decide +kernel
theorem fillAwayPrev : ∀(g:Owner)(x:FillerSite g)(v:Fin (M (prev g))),
    fillLabel g x≠ownerLabel ⟨prev g,v⟩ := by decide +kernel
theorem fillDisjointReserve : ∀(g:Owner)(x:FillerSite g)(y:ReservedSite g),
    fillLabel g x≠reserveLabel g y := by decide +kernel

#print axioms ownerLabel_inj
#print axioms ownerLabel_surj
#print axioms groupEmbedding
#print axioms armsMaskExact
#print axioms reservedOwnerAway
#print axioms reserveEmbedding
#print axioms seatEmbedding
#print axioms actualLoad_eq
#print axioms actualSent
#print axioms fillEmbedding
#print axioms fillAwayCurrent
#print axioms fillAwayPrev
#print axioms fillDisjointReserve
end FAHall2039.FAFullPacket1335
''')
(P/'FAFullPacket1335.lean').write_text(''.join(out))
print('source chars',len(''.join(out)),hashlib.sha256((P/'FAFullPacket1335.lean').read_bytes()).hexdigest())
