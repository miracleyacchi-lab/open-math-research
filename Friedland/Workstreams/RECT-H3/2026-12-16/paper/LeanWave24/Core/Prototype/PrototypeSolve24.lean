import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
namespace RectangularH3.Prototype24
open scoped BigOperators

abbrev Row (a m n : Nat) := Fin a × Fin m × Fin n

variable {F : Type*} [CommSemiring F]
variable {s a m n p q : Nat}

/-- Only the two character colours are needed for the prototype linear map. -/
def Local (A : Fin s → Fin a → F) (B : Fin s → Fin m → F) (C : Fin s → Fin n → F)
    (f : Fin a → Fin n → Fin p) (g : Fin a → Fin m → Fin q) : Prop :=
  ∀ Q : Fin a → Fin m → Fin n → F,
  ∃ (α : Fin s → Fin a → F) (β : Fin s → Fin m → Fin p → F)
    (γ : Fin s → Fin n → Fin q → F),
    ∀ i l k, (∑ t, (α t i*B t l*C t k + A t i*β t l (f i k)*C t k +
      A t i*B t l*γ t k (g i l))) = Q i l k

theorem solve_of_columns
    (A : Fin s → Fin a → F) (B : Fin s → Fin m → F) (C : Fin s → Fin n → F)
    (f : Fin a → Fin n → Fin p) (g : Fin a → Fin m → Fin q)
    (α : Fin s → Fin a → Row a m n → F)
    (β : Fin s → Fin m → Fin p → Row a m n → F)
    (γ : Fin s → Fin n → Fin q → Row a m n → F)
    (h : ∀ (i : Fin a) (l : Fin m) (k : Fin n) (j : Row a m n),
      (∑ t, (α t i j*B t l*C t k + A t i*β t l (f i k) j*C t k +
         A t i*B t l*γ t k (g i l) j)) = if (i,l,k)=j then 1 else 0) :
    Local A B C f g := by
  classical
  intro Q
  let w (j : Row a m n) := Q j.1 j.2.1 j.2.2
  refine ⟨fun t i => ∑ j, α t i j*w j, fun t l z => ∑ j, β t l z j*w j,
    fun t k z => ∑ j, γ t k z j*w j, ?_⟩
  intro i l k
  calc
    _ = ∑ t, ∑ j, (α t i j*B t l*C t k + A t i*β t l (f i k) j*C t k +
         A t i*B t l*γ t k (g i l) j)*w j := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, (if (i,l,k)=j then 1 else 0)*w j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,h]
    _ = Q i l k := by
      simp [ite_mul,eq_comm,w]

#print axioms solve_of_columns
end RectangularH3.Prototype24
