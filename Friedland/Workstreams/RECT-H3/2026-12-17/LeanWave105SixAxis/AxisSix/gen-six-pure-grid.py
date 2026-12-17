from collections import defaultdict
import json, sys
b=int(sys.argv[1]); c=b+7; R=(6*b*c+2*b+10)//(2*b+11)
M=[(i+1)*R//6-i*R//6 for i in range(6)]
D=[M[i]+M[(i+1)%6]-b for i in range(6)]
records=json.load(open(sys.argv[2]))[str(b)]
prefixS=defaultdict(int);prefixT=defaultdict(int);P=[[],[]]
for i,g,p,k in records:
 j=D[i]-1
 for u in range(k):
  P[j].append([i,g,p,prefixS[i],prefixT[j,g]])
  prefixS[i]+=p;prefixT[j,g]+=p
E=[c-M[g]-M[(g-1)%6] for g in range(6)]
K=[b-u for u in M]
X=[K[g]*E[g]-R+M[g]+M[(g-1)%6] for g in range(6)]
assert all(g not in (i,(i+1)%6) and D[i]+1<=p<=min(2*D[i]+1,E[g]) for i,g,p,n in records if n)
assert all(sum((j+2)*((prefixT[j,g]+E[g]-1)//E[g]) for j in (0,1))<=K[g] for g in range(6))
assert all(sum((j+1)*prefixT[j,g] for j in (0,1))>=X[g] for g in range(6))
assert [prefixS[i] for i in range(6)]==M
print('namespace RectangularH3.EarlyTransport46.SixPacket105.B'+str(b))
print('open scoped BigOperators')
print('open Packet')
print('set_option maxRecDepth 16384\nset_option maxHeartbeats 16000000')
def vec(l):return '['+','.join(map(str,l))+']'
print('def M (i : Fin 6) : ℕ := '+vec(M)+'.getD i.val 0')
print('def d (i : Fin 6) : Fin 2 := Fin.ofNat 2 ('+vec([u-1 for u in D])+'.getD i.val 0)')
print('def w (j : Fin 2) : ℕ := j.val+1')
print('def Q (j : Fin 2) (g : Fin 6) : ℕ := ('+vec([str([prefixT[j,g] for g in range(6)]) for j in [0,1]])+'.getD j.val []).getD g.val 0')
print('abbrev Owner (j : Fin 2) := {i : Fin 6 // d i=j}')
print('abbrev ok (i g : Fin 6) := i≠g ∧ finRotate 6 i≠g')
for j,Pj in enumerate(P):
 n=len(Pj); print(f'abbrev P{j} := Fin {n}')
 for k,(nm,typ) in enumerate([('sraw','Fin 6'),('target','Fin 6'),('size','ℕ'),('sstart','ℕ'),('tstart','ℕ')]):
  rhs=vec([p[k] for p in Pj])+'.getD p.val 0'
  if typ=='Fin 6':rhs='Fin.ofNat 6 ('+rhs+')'
  print(f'def {nm}{j} (p : P{j}) : {typ} := {rhs}')
 print(f'theorem class{j} : ∀ p : P{j},d (sraw{j} p)={j} := by decide +kernel')
 print(f'def source{j} (p : P{j}) : Owner {j} := ⟨sraw{j} p,class{j} p⟩')
 print(f'noncomputable def plan{j} : PhysicalPacketPlan96 (fun i : Owner {j} => M i.val) (Q {j}) (w {j}+1) (fun i g => ok i.val g) :=')
 print(f'  physicalPlanOfTable105 _ _ _ _ size{j} sstart{j} tstart{j} source{j} target{j}')
 print('    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
print('noncomputable def plan : PurePlans98 d M Q w ok := by')
print('  intro j\n  refine Fin.cases ?_ ?_ j\n  · exact plan0\n  · intro i\n    exact Fin.cases plan1 (fun q => q.elim0) i')
print(f'theorem grid : GridSpan 6 {b} {c} {R} := by')
print(f'  let roster : (Σ i : Fin 6, Fin (M i)) ≃ Fin {R} := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))')
print('  exact grid_of_canonical_pure_physical_plan101 (by decide +kernel) M roster d Q w plan')
print('    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
print('#print axioms grid\nend RectangularH3.EarlyTransport46.SixPacket105.B'+str(b))
