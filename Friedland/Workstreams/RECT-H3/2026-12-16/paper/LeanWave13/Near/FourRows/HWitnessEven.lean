import HOpen
import HKernel

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def evenHY (j p : Fin 2 × T) : ℂ :=
  if p.2 = j.2 then (if j.1=0 ∨ p.1=0 then 1 else -1) else 0

def evenHParam : SharedVar (Fin 2 × T) → ℂ :=
  Sum.elim (fun jp => evenHY jp.1 jp.2) (fun _ => 0)

private theorem even_pair_plus (i : T) (f : Fin 2 × T → ℂ) :
    sharedDot (sharedRel evenHParam (some (0,i))) f = f (0,i) + f (1,i) := by
  classical
  simp [sharedDot,sharedRel,sharedY,evenHParam,evenHY, Fintype.sum_prod_type,
    Fin.sum_univ_two,ite_mul]

private theorem even_pair_minus (i : T) (f : Fin 2 × T → ℂ) :
    sharedDot (sharedRel evenHParam (some (1,i))) f = f (0,i) - f (1,i) := by
  classical
  simp [sharedDot,sharedRel,sharedY,evenHParam,evenHY, Fintype.sum_prod_type,
    Fin.sum_univ_two,ite_mul, sub_eq_add_neg]

theorem even_h_witness (s : Option (Fin 2 × T) → ℂ) (hs : Function.Injective s) :
    HKills Prod.fst s evenHParam := by
  intro h direct radial
  have blocks (i : T) : (fun u d => h (u,(0,i),d)) = 0 ∧
      (fun u d => h (u,(1,i),d)) = 0 := by
    apply h_pair_slots (s (some (0,i))) (s (some (1,i)))
    · intro H
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (Option.some.inj (hs H)))
    · exact fun u => direct (0,i) u
    · exact fun u => direct (1,i) u
    · intro d
      simpa only [even_pair_plus] using radial (some (0,i)) d
    · intro d
      simpa only [even_pair_minus] using radial (some (1,i)) d
  funext ⟨u,⟨p,i⟩,d⟩
  fin_cases p
  · exact congrFun (congrFun (blocks i).1 u) d
  · exact congrFun (congrFun (blocks i).2 u) d

theorem even_h_open (s : Option (Fin 2 × T) → ℂ) (hs : Function.Injective s) :
    Contact.Generic (HKills Prod.fst s) :=
  h_open Prod.fst s ⟨evenHParam,even_h_witness s hs⟩

#print axioms even_h_open
end
end RectangularH3.OneSided
