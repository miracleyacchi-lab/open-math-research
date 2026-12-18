import json, pathlib,sys, hashlib
src=pathlib.Path(sys.argv[1])
d=json.loads(src.read_text())
assert [d[k] for k in ('a','b','c','rank')]==[16,71,131,689]
assert d['owner_counts']==[43]*15+[44]
rows=[]
assign=[0]*689
seen={}
for k,s in enumerate(d['receivers'][0]['slots']):
    l=list(s['completion'])
    for t in s['tickets']:
        l.extend([t['eval']]*(1+len(t['pure'])+(t['combination']['dimension'] if t['combination'] else 0)))
    assert len(l)==28
    for j in l:
        assert 43<=j<645
        assert seen.get(j,k)==k
        seen[j]=k;assign[j]=k
    rows.append(l)
assert len(rows)==44 and set(seen)==set(range(43,645))
p='''import PairedCyclicThird186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 16) : ℕ := if g=15 then 44 else 43
def start (g : Fin 16) : ℕ := 43*g.val
theorem endpoint (g : Fin 16) : start g + mass g≤689 := by
  fin_cases g <;> decide +kernel
theorem disjoint (g h : Fin 16) (hg : g<h) : start g + mass g≤start h := by
  have h15 : g≠15 := by
    intro he
    subst g
    have hh := h.isLt
    change 15<h.val at hg
    omega
  have hval : g.val<h.val := hg
  simp only [start,mass,if_neg h15]
  omega
theorem totalMass : (∑ g,mass g)=689 := by decide +kernel

def roster : (Σ g,Fin (mass g)) ≃ Fin 689 :=
  intervalRoster mass start endpoint disjoint totalMass

def next : Equiv.Perm (Fin 16) := finRotate 16
theorem noFixed (g : Fin 16) : next g≠g := by fin_cases g <;> decide +kernel

def labels0 (i : Fin 44) : List ℕ :=
  match i.val with
'''
p+=''.join('  | '+str(i)+' => ['+','.join(map(str,row))+']\n' for i,row in enumerate(rows))
p+='  | _ => []\n\n'
p+='def rawSlot0 (x : ℕ) : ℕ := (#['+','.join(map(str,assign))+'] : Array ℕ)[x]!\n'
p+='''
theorem checks0 (i : Fin 44) :
    (labels0 i).length=28 ∧
    (labels0 i).all (fun x => (43≤x) && (x<645) && (rawSlot0 x == i.val))=true := by
  fin_cases i <;> decide +kernel

private theorem markSpec (i : Fin 44) (j : Fin 28) :
    let n := (labels0 i)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (checks0 i).1.symm)
    43≤n ∧ n<645 ∧ rawSlot0 n=i.val := by
  dsimp only
  have hj : j.val<(labels0 i).length := Nat.lt_of_lt_of_eq j.isLt (checks0 i).1.symm
  have h := List.all_eq_true.mp (checks0 i).2 _ (List.getElem_mem hj)
  have hh : (43≤(labels0 i)[j.val]'hj ∧ (labels0 i)[j.val]'hj<645) ∧
      rawSlot0 ((labels0 i)[j.val]'hj)=i.val := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] using h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

def mark0 (i : Fin 44) (j : Fin 28) : Fin 689 :=
  ⟨(labels0 i)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (checks0 i).1.symm),
    (markSpec i j).2.1.trans_le (by decide)⟩

def slot0 (x : Fin 689) : Fin 44 :=
  ⟨rawSlot0 x.val % 44,Nat.mod_lt _ (by decide)⟩

theorem markFits0 (i : Fin 44) (j : Fin 28) : slot0 (mark0 i j)=i := by
  apply Fin.ext
  change rawSlot0 ((mark0 i j).val) % 44=i.val
  have h : rawSlot0 ((mark0 i j).val)=i.val := (markSpec i j).2.2
  rw [h, Nat.mod_eq_of_lt i.isLt]

theorem exterior0 (i : Fin 44) (j : Fin 28) :
    (roster.symm (mark0 i j)).1≠0 ∧ (roster.symm (mark0 i j)).1≠next.symm 0 := by
  let v := roster.symm (mark0 i j)
  have hv : start v.1+v.2.val=(mark0 i j).val :=
    congrArg Fin.val (roster.apply_symm_apply (mark0 i j))
  have hlo : 43≤(mark0 i j).val := (markSpec i j).1
  have hhi : (mark0 i j).val<645 := (markSpec i j).2.1
  have hvWidth := v.2.isLt
  constructor
  · intro he
    change v.1=0 at he
    have hs := congrArg start he
    have hm := congrArg mass he
    change start v.1=0 at hs
    change mass v.1=43 at hm
    omega
  · intro he
    change v.1=(15 : Fin 16) at he
    have hs := congrArg start he
    change start v.1=645 at hs
    omega

/-- All 1,232 columns of the first ordinary receiver share one
specialization of its literal, fixed polynomial third quotient. -/
theorem ordinary0_third (T : Fin 87 ⊕ Fin 44 ≃ Fin 131) :
    ∃ q : RawVar 689 131 → ℂ,
      (pivotBlock T ((markRows (b:=131) (thirdHead roster next noFixed 0)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark0 i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 0))).map (eval q))=axis i :=
  specialize_receipt_third (c:=131) roster next noFixed 0 T slot0 id mark0 exterior0 markFits0

#print axioms ordinary0_third
end
end RectangularH3.SmallWide.Paired186.Ordinary
'''
pathlib.Path('PairedOrdinaryThird0186.lean').write_text(p)
print(f"receiver0 seats={len(rows)}, columns={sum(map(len,rows))}, used labels={len(seen)}, receipt sha256={hashlib.sha256(src.read_bytes()).hexdigest()}")
