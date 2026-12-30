#!/usr/bin/env python3
"""Replace failed quadratic dependent pair test by exact one-site inverse
codes, owner and reservation flags. Same original literal seat labels."""
from pathlib import Path
import json,hashlib
P=Path(__file__).resolve().parent
X=json.load(open(P/'FA-FullPacketSeat-13-13-35-101.json'))
O=X['owners'];R=X['receivers'];r=101
def lit(v):return '#['+', '.join(map(lit,v))+']' if isinstance(v,list) else str(v)
owner=[None]*r
for o in O:
 for j in range(o['M']):owner[o['start']+j]=o['owner']
assert None not in owner
codes=[];flags=[]
for g,rr in enumerate(R):
 inv=[0]*r;fl=[0]*r;used=set()
 for s in rr['seats']:
  for j,z in enumerate(s['filler']):
   assert z not in used and j<16;used.add(z);inv[z]=16*s['seat']+j
 for z in rr['reserved']:fl[z]=1
 codes.append(inv);flags.append(fl)
head='''import FAFullPacket1335Seats
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
'''
src=head+'''
abbrev FillerSite (g:Owner) := Σ s:Fin (ell g),Fin (K g-loadLiteral g s)
def fillRaw (g:Owner)(x:FillerSite g):Nat := fillData[g.val]![x.1.val]![x.2.val]!
theorem fillBound : ∀(g:Owner)(x:FillerSite g),fillRaw g x<101 := by decide +kernel
def fillLabel (g:Owner)(x:FillerSite g):Label := ⟨fillRaw g x,fillBound g x⟩

def fillerCode (g:Owner)(x:FillerSite g):Nat := x.1.val*16+x.2.val
'''
src+=f'def fillerDecodeData : Array (Array Nat) := {lit(codes)}\ndef ownerCodeData : Array Nat := {lit(owner)}\ndef reserveFlagData : Array (Array Nat) := {lit(flags)}\n'
src+='''
def fillerDecode (g:Owner)(x:Label):Nat := fillerDecodeData[g.val]![x.val]!
def ownerCode (x:Label):Nat := ownerCodeData[x.val]!
def reserveFlag (g:Owner)(x:Label):Nat := reserveFlagData[g.val]![x.val]!

theorem Ksmall : ∀g:Owner,K g<16 := by decide +kernel
theorem ownerCode_label : ∀ (i:Owner)(v:Fin (M i)),ownerCode (ownerLabel ⟨i,v⟩)=i.val := by decide +kernel
theorem reserveFlag_true : ∀ (g:Owner)(x:ReservedSite g),reserveFlag g (reserveLabel g x)=1 := by decide +kernel

/-- Each literal filler label independently resolves to its unique
actual seat code, stays outside both fixed owners and is unreserved. -/
def fillerSiteGood (g:Owner)(x:FillerSite g):Prop :=
  fillerDecode g (fillLabel g x)=fillerCode g x ∧
  ownerCode (fillLabel g x)≠g.val ∧
  ownerCode (fillLabel g x)≠(prev g).val ∧ reserveFlag g (fillLabel g x)=0
instance (g:Owner)(x:FillerSite g):Decidable (fillerSiteGood g x) := by
  unfold fillerSiteGood
  infer_instance
'''
for g in range(13):src+=f'theorem fillerData{g:02} : ∀x:FillerSite ({g}:Owner),fillerSiteGood {g} x := by decide +kernel\n'
src+='''
theorem fillerSiteAll : ∀(g:Owner)(x:FillerSite g),fillerSiteGood g x := by
  intro g
  have h:g.val=0 ∨ g.val=1 ∨ g.val=2 ∨ g.val=3 ∨ g.val=4 ∨
    g.val=5 ∨ g.val=6 ∨ g.val=7 ∨ g.val=8 ∨ g.val=9 ∨ g.val=10 ∨
    g.val=11 ∨ g.val=12 := by have:=g.isLt;omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
'''
for g in range(13):src+=f'  · have eq:g=({g}:Owner):=Fin.ext h\n    subst g\n    exact fillerData{g:02}\n'
src+='''#print axioms fillerSiteAll
#print axioms ownerCode_label
#print axioms reserveFlag_true
end FAHall2039.FAFullPacket1335
'''
(P/'FAFullPacket1335FillData.lean').write_text(src)
final='''import FAFullPacket1335FillData
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

/-- Exact injection of the real seat and local filler number via radix16,
using the actual K<16. No quadratic finite pair scan. -/
theorem fillerCode_inj (g:Owner) : Function.Injective (fillerCode g) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ he
  change s.val*16+u.val=t.val*16+v.val at he
  have k:=Ksmall g
  have hu:u.val<16 := by have:=u.isLt;omega
  have hv:v.val<16 := by have:=v.isLt;omega
  have e:s=t := Fin.ext (by omega)
  subst t
  have e:u=v := Fin.ext (by omega)
  cases e
  rfl

theorem fill_inj (g:Owner) : Function.Injective (fillLabel g) := by
  intro x y h
  apply fillerCode_inj g
  rw [←(fillerSiteAll g x).1,←(fillerSiteAll g y).1,h]
def fillEmbedding (g:Owner) : FillerSite g↪Label := ⟨fillLabel g,fill_inj g⟩
theorem fillAwayCurrent : ∀(g:Owner)(x:FillerSite g)(v:Fin (M g)),
    fillLabel g x≠ownerLabel ⟨g,v⟩ := by
  intro g x v h
  apply (fillerSiteAll g x).2.1
  rw [h,ownerCode_label]
theorem fillAwayPrev : ∀(g:Owner)(x:FillerSite g)(v:Fin (M (prev g))),
    fillLabel g x≠ownerLabel ⟨prev g,v⟩ := by
  intro g x v h
  apply (fillerSiteAll g x).2.2.1
  rw [h,ownerCode_label]
theorem fillDisjointReserve : ∀(g:Owner)(x:FillerSite g)(y:ReservedSite g),
    fillLabel g x≠reserveLabel g y := by
  intro g x y h
  have h0:reserveFlag g (fillLabel g x)=0 := (fillerSiteAll g x).2.2.2
  rw [h,reserveFlag_true] at h0
  contradiction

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
'''
(P/'FAFullPacket1335.lean').write_text(final)
m=json.loads((P/'FAFullPacket1335.stage-manifest.json').read_text())[:-1]
for name,dep in [('FAFullPacket1335FillData','FAFullPacket1335Seats'),('FAFullPacket1335','FAFullPacket1335FillData')]:
 f=P/(name+'.lean');m.append(dict(module=name,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),bytes=len(f.read_bytes()),depends=dep))
(P/'FAFullPacket1335.stage-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
print('single filler checks',sum(len(x['filler'])for x in R))
