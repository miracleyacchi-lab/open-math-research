from collections import defaultdict
import json, sys
b=int(sys.argv[1]); c=b+6; R=(5*b*c+2*b+8)//(2*b+9)
M=[(i+1)*R//5-i*R//5 for i in range(5)]
D=[M[i]+M[(i+1)%5]-b for i in range(5)]
records=json.load(open(sys.argv[2]))[str(b)]["packets"]
prefixS=defaultdict(int);prefixT=defaultdict(int);P=[[],[]]
for i,g,p,k in records:
 j=D[i]-1
 for u in range(k):
  P[j].append([i,g,p,prefixS[i],prefixT[j,g]])
  prefixS[i]+=p;prefixT[j,g]+=p
E=[c-M[g]-M[(g-1)%5] for g in range(5)]
K=[b-u for u in M]
X=[K[g]*E[g]-R+M[g]+M[(g-1)%5] for g in range(5)]
assert all(g not in (i,(i+1)%5) and D[i]+1<=p<=min(2*D[i]+1,E[g]) for i,g,p,n in records if n)
assert all(sum((j+2)*((prefixT[j,g]+E[g]-1)//E[g]) for j in (0,1))<=K[g] for g in range(5))
assert all(sum((j+1)*prefixT[j,g] for j in (0,1))>=X[g] for g in range(5))
assert [prefixS[i] for i in range(5)]==M
print('import ThirdCanonicalActualPacketWidth103\nimport ThirdPhysicalTable105')
print('namespace RectangularH3.EarlyTransport46.FivePacket106.B'+str(b))
print('open scoped BigOperators')
print('open Packet')
print('set_option maxRecDepth 16384\nset_option maxHeartbeats 16000000')
def vec(l):return '['+','.join(map(str,l))+']'
print('def M (i : Fin 5) : ℕ := '+vec(M)+'.getD i.val 0')
print('def d (i : Fin 5) : Fin 2 := Fin.ofNat 2 ('+vec([u-1 for u in D])+'.getD i.val 0)')
print('def w (j : Fin 2) : ℕ := j.val+1')
print('def Q (j : Fin 2) (g : Fin 5) : ℕ := ('+vec([str([prefixT[j,g] for g in range(5)]) for j in [0,1]])+'.getD j.val []).getD g.val 0')
print('abbrev Owner (j : Fin 2) := {i : Fin 5 // d i=j}')
print('abbrev ok (i g : Fin 5) := i≠g ∧ finRotate 5 i≠g')
for j,Pj in enumerate(P):
 n=len(Pj); print(f'abbrev P{j} := Fin {n}')
 for k,(nm,typ) in enumerate([('sraw','Fin 5'),('target','Fin 5'),('size','ℕ'),('sstart','ℕ'),('tstart','ℕ')]):
  rhs=vec([p[k] for p in Pj])+'.getD p.val 0'
  if typ=='Fin 5':rhs='Fin.ofNat 5 ('+rhs+')'
  print(f'def {nm}{j} (p : P{j}) : {typ} := {rhs}')
 print(f'theorem class{j} : ∀ p : P{j},d (sraw{j} p)={j} := by decide +kernel')
 print(f'def source{j} (p : P{j}) : Owner {j} := ⟨sraw{j} p,class{j} p⟩')
 print(f'noncomputable def plan{j} : PhysicalPacketPlan96 (fun i : Owner {j} => M i.val) (Q {j}) (w {j}+1) (fun i g => ok i.val g) :=')
 print(f'  physicalPlanOfTable105 _ _ _ _ size{j} sstart{j} tstart{j} source{j} target{j}')
 print('    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
print('noncomputable def plan : PurePlans98 d M Q w ok := by')
print('  intro j\n  refine Fin.cases ?_ ?_ j\n  · exact plan0\n  · intro i\n    exact Fin.cases plan1 (fun q => q.elim0) i')
print(f'theorem grid : GridSpan 5 {b} {c} {R} := by')
print(f'  let roster : (Σ i : Fin 5, Fin (M i)) ≃ Fin {R} := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))')
print('  refine grid_of_actual_width_canonical_plan103 (by decide +kernel) M roster d Q w plan')
print('    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)')
print('  intro g j p hg')
print('  subst g')
print('  revert p')
print('  refine Fin.cases ?_ ?_ j')
print(f'  · change ∀ p : P0, size0 p ≤ {c}-(M (target0 p)+M ((finRotate 5).symm (target0 p)))')
print('    decide +kernel')
print('  · intro j')
print('    refine Fin.cases ?_ (fun q => q.elim0) j')
print(f'    change ∀ p : P1, size1 p ≤ {c}-(M (target1 p)+M ((finRotate 5).symm (target1 p)))')
print('    decide +kernel')
print('#print axioms grid\nend RectangularH3.EarlyTransport46.FivePacket106.B'+str(b))
