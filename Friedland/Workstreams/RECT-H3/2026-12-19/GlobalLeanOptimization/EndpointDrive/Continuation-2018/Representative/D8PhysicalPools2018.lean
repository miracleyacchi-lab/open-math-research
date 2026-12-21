import LinkedStencil1920
import Lean.Elab.Tactic.Omega

namespace RectangularH3.D8Representative
open Gale

def d8PoolIndex2018 (t : Fin 8) (j : Fin 15) : Fin 437 :=
  ⟨if j.val = 0 then 436 else 14*t.val+j.val-1, by
    have ht := t.isLt
    have hj := j.isLt
    split <;> omega⟩

def d8Pool2018 (t : Fin 8) : Fin 15 ↪ Fin 437 where
  toFun := d8PoolIndex2018 t
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have ht := t.isLt
    have hv := congrArg Fin.val h
    apply Fin.ext
    change (if i.val=0 then 436 else 14*t.val+i.val-1) =
      (if j.val=0 then 436 else 14*t.val+j.val-1) at hv
    by_cases h0 : i.val = 0
    · by_cases h1 : j.val = 0
      · exact h0.trans h1.symm
      · rw [if_pos h0, if_neg h1] at hv
        omega
    · by_cases h1 : j.val = 0
      · rw [if_neg h0, if_pos h1] at hv
        omega
      · rw [if_neg h0, if_neg h1] at hv
        omega

def d8Slots2018 : LinkedIndex1920 → Fin 15
  | .inl _ => 0
  | .inr (_, .inl i) => ⟨i.val+1, by have := i.isLt; omega⟩
  | .inr (t, .inr _) => ⟨t.val+7, by have := t.isLt; omega⟩

theorem d8Pool_shared2018 (t : Fin 8) : d8Pool2018 t 0 = 436 := rfl

theorem d8Pool_private_disjoint2018 (s t : Fin 8) (hst : s ≠ t) (i j : Fin 15)
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) : d8Pool2018 s i ≠ d8Pool2018 t j := by
  intro h
  have hv := congrArg Fin.val h
  have hi' := i.isLt
  have hj' := j.isLt
  have hst' : s.val ≠ t.val := fun e => hst (Fin.ext e)
  change (if i.val=0 then 436 else 14*s.val+i.val-1) =
    (if j.val=0 then 436 else 14*t.val+j.val-1) at hv
  rw [if_neg hi, if_neg hj] at hv
  omega

#print axioms d8Pool_private_disjoint2018
end RectangularH3.D8Representative
