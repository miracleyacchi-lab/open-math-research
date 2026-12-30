import json,hashlib
from pathlib import Path
W=Path(__file__).resolve().parent
P=json.loads((W/'FA-PhysicalPlan-13-13-35-101.json').read_bytes()); C=json.loads((W.parent/'h3-dot-fa-window/FA-FullPacketSeat-13-13-35-101.json').read_bytes());T=P['transfers']
def arr(x): return '#['+','.join(arr(t) if isinstance(t,list) else str(t) for t in x)+']'
N=[];Pref=[];Rows=[]
for g,R in enumerate(P['receivers']):
 # current index i=0 first predecessor (already fixed; zero accumulated rows); step i goes to g−2−i.
 seq=[(g-1-j)%13 for j in range(12)]; n=[];pref=[[0]*R['ell']]; row=[]
 rawR=C['receivers'][g]
 reserved={}
 for gr in rawR['assignments']:
  for pos,x in enumerate(gr['labels']):reserved[x]=(gr['owner'],gr['group'],pos)
 filler={}
 for S in rawR['seats']:
  for j,x in enumerate(S['filler']):filler[x]=(S['seat'],j)
 for i in seq[1:]:
  rr=[]
  for j,vs in enumerate(R['byOwnerSeat'][i]):
   out=[]
   for v in vs:
    x=v['eval']; h=0 if v['kind']=='ordinary' else v['p']+1
    if x in reserved:
      own,gp,idx=reserved[x]; rest=[1,own,gp,idx]
    else:
      sj,idx=filler[x];assert sj==j;rest=[0,0,0,idx]
    out.append([x,v['pivot'],h]+rest)
   rr.append(out)
  counts=list(map(len,rr));n.append(counts);pref.append([a+b for a,b in zip(pref[-1],counts)]); row.append(rr)
 assert pref[-1]==[R['K']]*R['ell']
 N.append(n);Pref.append(pref);Rows.append(row)
out=['import FA1335PhysicalData2039','import FAFullPacket1335','import FAV24PacketRecipes2039','import FAV24ReceiverPlanWitness2039','namespace RectangularH3.FAActual13352039','open RectangularH3.FA2039S Matrix','open FAHall2039.FAFullPacket1335 (M d K ell prev Owner Label ReservedSite FillerSite reserveLabel fillLabel seat)','set_option maxRecDepth 100000','set_option maxHeartbeats 30000000']
out+=['def newCountData : Array (Array (Array Nat)) := '+arr(N),'def prefixData : Array (Array (Array Nat)) := '+arr(Pref),'def rowData : Array (Array (Array (Array (Array Nat)))) := '+arr(Rows),
'def reverseTag (g : Owner) (i : Fin 12) : Owner := reverseOwner2039 g i',
'def m (g : Owner) (i : Fin 12) : ℕ := M (reverseTag g i)',
'def dk (g : Owner) (i : Fin 11) : ℕ := d (reverseTag g i.succ)',
'def ks (g : Owner) (i : Fin 11) : ℕ := b-m g i.castSucc',
'def n (g : Owner) (i : Fin 11) (j : Fin (ell g)) : ℕ := newCountData[g.val]![i.val]![j.val]!',
'def pref (g : Owner) (i : Fin 12) (j : Fin (ell g)) : ℕ := prefixData[g.val]![i.val]![j.val]!',
'def Rrow (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Array Nat := rowData[g.val]![i.val]![j.val]![u.val]!',
'def rowEvalNat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[0]!',
'def rowPivotNat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[1]!',
'def rowTransferNat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[2]!',
'def rowReserved (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Bool := decide ((Rrow g i j u)[3]!=0)',
'def rowReservedOwner (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[4]!',
'def rowReservedGroup (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[5]!',
'def rowSitePos (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : ℕ := (Rrow g i j u)[6]!',
'theorem rowEvalBound : ∀g i j u,rowEvalNat g i j u<r := by decide +kernel',
'theorem rowPivotBound : ∀g i j u,rowPivotNat g i j u<m g i.succ := by decide +kernel',
'theorem rowTransferBound : ∀g i j u,rowTransferNat g i j u≤ntr := by decide +kernel',
'def rowEval (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Fin r := ⟨rowEvalNat g i j u,rowEvalBound g i j u⟩',
'def rowPivot (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Fin (m g i.succ) := ⟨rowPivotNat g i j u,rowPivotBound g i j u⟩',
'def transferIdx (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) (h : rowTransferNat g i j u≠0) : Fin ntr := ⟨rowTransferNat g i j u-1, by have hb:=rowTransferBound g i j u;omega⟩',
'theorem pref_init : ∀g j,pref g 0 j=0 := by decide +kernel',
'theorem pref_final : ∀g j,pref g (Fin.last 11) j=K g := by decide +kernel',
'theorem pref_next : ∀g i:Owner,True := by decide', # replaced below
'theorem count_next : ∀g (i:Fin 11) j,pref g i.castSucc j+n g i j=pref g i.succ j := by decide +kernel',
'theorem pref_cap : ∀g i j,pref g i j≤K g := by decide +kernel',
'theorem m_sizes : ∀g i,K g≤m g i ∧ m g i≤b := by decide +kernel',
'theorem m_split : ∀g i,ks g i+dk g i=m g i.succ := by decide +kernel',
'theorem prev_tag : ∀g:Owner,reverseTag g 0=prev g := by decide +kernel',
'theorem next_tag : ∀g (i:Fin 11),next (reverseTag g i.succ)=reverseTag g i.castSucc := by decide +kernel',
'theorem owner_at_eval : ∀g i j u,owner (rowEval g i j u)=reverseTag g i.succ := by decide +kernel',
'theorem receiverDims : ∀g:Owner,K g=b-M g ∧ ell g=c-(M g+m g 0) ∧ M g+m g 0≤c ∧ M g≤b := by decide +kernel',
'end RectangularH3.FAActual13352039']
out=[x for x in out if not x.startswith('theorem pref_next')]
# use valid Bool comparison
s='\n'.join(out).replace('decide ((Rrow g i j u)[3]!=0)','decide ((Rrow g i j u)[3]!≠0)')
(W/'FA1335ReceiverRowsData2039.lean').write_text(s+'\n')
print('rows literal count',sum(sum(sum(len(v) for v in s) for s in rec) for rec in Rows))
