from pathlib import Path
import numpy as np,sys
R=Path(sys.argv[1]); O=Path(sys.argv[2]); data=np.load(R/'h3-publish-1422/BAND/Numeric/pilot-gale.npz')
arr=lambda v:'#['+','.join(map(arr,v))+']' if isinstance(v,list) else str(v)
coeff=data['L'][:,5:].tolist()
s=(R/'h3-publish-1353/D8Gale/Verified/D8GaleTwoSize1353.lean').read_text()
k=s.index('abbrev T'); r=s.index('private theorem change_marks')
s=s[:k]+f'''abbrev T := Fin 7 ⊕ Fin 1
def d (_ : T) : Nat := 5
def o (t : T) : Nat := t.elim (fun _ => 12) (fun _ => 11)
abbrev D (t : T) := Fin (d t)
abbrev O (t : T) := Fin (o t)
abbrev I (t : T) := D t ⊕ O t
abbrev Big := Fin 5 ⊕ Fin 12
abbrev Small := Fin 5 ⊕ Fin 11

private def a : Array (Array Nat) := {arr(coeff)}
def coeff12 (i : Fin 5) : Big → ℂ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => ((a[i.val]!)[j.val]! : Nat))

def keep : Small ↪ Big where
  toFun := Sum.map id (Fin.castLE (by decide))
  inj' := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · rename_i x y
      have hh := Sum.inr.inj h
      have he : x = y := Fin.ext (congrArg (@Fin.val 12) hh)
      exact congrArg Sum.inr he

def coeff11 (i : Fin 5) (t : Small) : ℂ := coeff12 i (keep t)

def coeff : ∀ t : T, D t → I t → ℂ
  | .inl _ => coeff12
  | .inr _ => coeff11

theorem coeff_donor (t : T) (i j : D t) : coeff t i (.inl j) = if j=i then 1 else 0 := by
  cases t <;> rfl

/-- Exact zero extension of the omitted owner. Donors, all ambient pair
equations, and retained mark coordinates are unchanged. -/
theorem nested_gale_1353 (s : Big ↪ Fin 135)
    (x y : Fin 135 → Fin 13 → ℂ) (h : GaleDirect s coeff12 x y) :
    GaleDirect (keep.trans s) coeff11 x y := by
  classical
  intro F hF hsum t
  let E (u : Big) : Fin 13 → Fin 13 → ℂ :=
    if hu : u ∈ Set.range keep then F (Classical.choose hu) else 0
  have he (t : Small) : E (keep t) = F t := by
    have hh : keep t ∈ Set.range keep := ⟨t,rfl⟩
    simp only [E,dif_pos hh]
    exact congrArg F (keep.injective (Classical.choose_spec hh))
  have hz (u : Big) (hu : u ∉ Set.range keep) : E u = 0 := dif_neg hu
  have hE (u : Big) : Nodal.Ann x y (s u) (E u) := by
    by_cases hu : u ∈ Set.range keep
    · obtain ⟨a,rfl⟩ := hu
      rw [he]
      exact hF a
    · rw [hz _ hu]
      exact Nodal.ann_zero x y _
  have hS (r : Fin 5) (j i : Fin 13) : ∑ u, coeff12 r u * E u j i = 0 := by
    refine Eq.trans ?_ (hsum r j i)
    symm
    apply Fintype.sum_of_injective keep keep.injective
    · intro u hu
      rw [hz _ hu]
      simp
    · intro u
      rw [he]
      rfl
  rw [← he]
  exact h E hE hS (keep t)

'''+s[r:]
l=s.index('theorem grid_13_38_375_of_two_gale_witnesses1353')
r=s.index('  classical',l)
s=s[:l]+'''theorem grid_13_13_95_of_one_gale_witness1422
    (hBig : ∃ s : Big ↪ Fin 135, ∃ x y : Fin 135 → Fin 13 → ℂ,
      GaleDirect s coeff12 x y) : GridSpan 13 13 95 135 := by
'''+s[r:]
a=s.index('    | inl b => obtain')
b=s.index('  refine Gale.grid_of_gale_blocks',a)
s=s[:a]+'''    | inl b => obtain ⟨s,h⟩ := hBig; exact change_marks coeff12 s (eLabel (.inl b)) h
    | inr b =>
      obtain ⟨s,x,y,h⟩ := hBig
      exact change_marks coeff11 (keep.trans s) (eLabel (.inr b)) ⟨x,y,nested_gale_1353 s x y h⟩
'''+s[b:]
s=s.replace('RectangularH3.Case3aD8Gale','RectangularH3.BandPilotGale').replace('Fin 437','Fin 135').replace('Fin 38','Fin 13').replace('375','95').replace('= 62','= 40')
s=s.replace('#print axioms grid_13_38_95_of_two_gale_witnesses1353','#print axioms nested_gale_1353\n#print axioms grid_13_13_95_of_one_gale_witness1422')
(O/'BandPilotGaleGlue1422.lean').write_text(s)
