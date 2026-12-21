import LinkedStencil1920
import GaleOwners

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

def linkedSlot2018 {R : Type*} (s : R) (p : Fin 8 → Fin 6 ⊕ Unit → R) :
    LinkedIndex1920 → R
  | .inl _ => s
  | .inr (i, j) => p i j

private theorem sum_linked2018 (r : Fin 8) (v : LinkedIndex1920 → ℂ) :
    (∑ j, (linkedL1920 r j : ℂ) * v j) =
      v (.inl ()) + ∑ j : Fin 6 ⊕ Unit, v (.inr (r, j)) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [linkedL1920, Int.cast_one, one_mul]
  have h (i : Fin 8) :
      (∑ j : Fin 6 ⊕ Unit, ((if i=r then 1 else 0 : ℤ) : ℂ) * v (.inr (i,j))) =
        if i=r then ∑ j : Fin 6 ⊕ Unit, v (.inr (i,j)) else 0 := by
    by_cases hi : i=r <;> simp [hi]
  simp_rw [h]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- From the actual linked test, each pool's eight owner sums can have no
common nonzero shared-arm form. Owner variables are distinct between rows
even if `p i j` repeats a physical label. -/
theorem linked_intersection_zero2018
    {R A B : Type*} [Fintype A] [Fintype B]
    (s : R) (p : Fin 8 → Fin 6 ⊕ Unit → R)
    (x : R → A → ℂ) (y : R → B → ℂ)
    (h : GaleDirect (linkedSlot2018 s p) (fun t j => (linkedL1920 t j : ℂ)) x y)
    (F : B → A → ℂ) (hF : Ann x y s F)
    (U : Fin 8 → (Fin 6 ⊕ Unit) → B → A → ℂ)
    (hU : ∀ t i, Ann x y (p t i) (U t i))
    (hSum : ∀ t j i, F j i + ∑ k, U t k j i = 0) :
    F = 0 := by
  let V : LinkedIndex1920 → B → A → ℂ := fun
    | .inl _ => F
    | .inr (t, i) => U t i
  have hV : ∀ t, Ann x y (linkedSlot2018 s p t) (V t) := by
    rintro (u | ⟨t,i⟩)
    · exact hF
    · exact hU t i
  have hS (t : Fin 8) (j : B) (i : A) :
      ∑ k, (linkedL1920 t k : ℂ) * V k j i = 0 := by
    rw [sum_linked2018 t (fun k => V k j i)]
    exact hSum t j i
  exact h V hV hS (.inl ())

#print axioms linked_intersection_zero2018
end RectangularH3.D8Representative
