import FourthGapRoutes

namespace RectangularH3.OneSided.Many.TailPlus.Fourth
noncomputable section
set_option linter.unusedSectionVars false

variable {t : ℕ}

def small (ht : t≤4) (i : Fin t) : Fin 4 :=
  ⟨i.val,by have hi := i.isLt;omega⟩

def palette : Q t → Fin 4
  | .inl i => small (by decide) i
  | .inr i => ⟨(i.val+2)%4,by omega⟩

def idx (ht : 2≤t) (d : Fin 4) : Q t :=
  if d=0 then .inl 0 else if d=1 then .inl 1
  else if d=2 then .inr ⟨0,by omega⟩ else .inr ⟨1,by omega⟩

theorem palette_idx (ht : 2≤t) (d : Fin 4) :
    palette (idx ht d) = d := by
  fin_cases d <;> rfl

def shift (d : Fin 4) (j : Fin t) : Fin 4 :=
  ⟨(d.val+j.val+1)%4,by omega⟩

def sendShift (ht : 2≤t) (p : Q t) (j : Fin t) : Q t :=
  idx ht (shift (palette p) j)

theorem sendShift_color_inj (ht : 2≤t) (hu : t≤3) (p : Q t) :
    Function.Injective (palette ∘ sendShift ht p) := by
  intro i j he
  simp only [Function.comp_apply,sendShift,palette_idx] at he
  have hp := (palette p).isLt
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  change ((palette p).val+i.val+1)%4=((palette p).val+j.val+1)%4 at hv
  exact Fin.ext (by omega)

theorem sendShift_ne (ht : 2≤t) (hu : t≤3) (p : Q t) (j : Fin t) :
    sendShift ht p j ≠ p := by
  intro he
  have h := congrArg palette he
  rw [sendShift,palette_idx] at h
  have hv := congrArg Fin.val h
  have hp := (palette p).isLt
  have hj := j.isLt
  change ((palette p).val+j.val+1)%4=(palette p).val at hv
  omega

#print axioms sendShift_color_inj
#print axioms sendShift_ne
end
end RectangularH3.OneSided.Many.TailPlus.Fourth
