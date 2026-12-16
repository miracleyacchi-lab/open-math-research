import SwitchLinear
import SwapBasis
import Mathlib.Data.Fintype.Card

/-! Finite indexing for two receivers sharing their ordinary labels and
one pivot belonging to neither receiver. -/
namespace RectangularH3.Four
open GroupSizes
noncomputable section
variable {x y : ℕ}

abbrev Common (x y : ℕ) := { p : Stamps x y // p ≠ switch x y }
abbrev Overlap (x y : ℕ) := Fin 3 ⊕ Common x y

def splice (t : Fin 3) (p : Stamps x y) : Overlap x y :=
  if h : p = switch x y then .inl t else .inr ⟨p,h⟩

def pivotOnly {V : Type*} [Zero V] (u : V) (p : Stamps x y) : V :=
  if p = switch x y then u else 0

def charge (t : Fin 2) (p : Overlap x y) : ℂ :=
  p.elim (fun i => if i = Fin.castLE (by decide : 2 ≤ 3) t ∨ i = 2 then 1 else 0) (fun _ => 1)

variable {V : Type*} [AddCommMonoid V]

theorem splice_sum (t : Fin 3) (F : Overlap x y → V) :
    ∑ p : Stamps x y, F (splice t p) = F (.inl t) + ∑ p : Common x y, F (.inr p) := by
  have h₁ : ∑ p ∈ (Finset.univ.erase (switch x y)), F (splice t p) =
      ∑ p : Common x y, F (.inr p) := by
    refine (Finset.sum_subtype (p := fun p : Stamps x y => p ≠ switch x y) _ (by simp) _).trans ?_
    exact Finset.sum_congr rfl (fun p _ => by simp [splice,p.property])
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (switch x y)),h₁]
  simp [splice,add_comm]

theorem pivot_sum (u : V) : ∑ p : Stamps x y, pivotOnly u p = u := by
  simp [pivotOnly]

variable [Module ℂ V]

theorem charge_sum (t : Fin 2) (F : Overlap x y → V) :
    ∑ p, charge t p • F p =
      (∑ p, F (splice (Fin.castLE (by decide : 2 ≤ 3) t) p)) + F (.inl 2) := by
  rw [Fintype.sum_sum_type,splice_sum]
  fin_cases t <;> simp [charge,Fin.sum_univ_succ,add_assoc,add_left_comm,add_comm]

omit [Module ℂ V] in
theorem coeff_pivot {k : Stamps x y} {l : Fin 2} (F : V) (ν : V → Fin 2 → ℂ)
    (hν : ν 0 = 0) :
    ν (pivotOnly F k) l =
      single (switch x y) (ν F) (k,l) := by
  by_cases h : k = switch x y <;> simp [pivotOnly,single,h,hν]

end
end RectangularH3.Four
