import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal receiving projection without importing complex analysis,
tangent-space definitions, matrix inverses or polynomial charts. -/
namespace RectangularH3.Centered.AmbientCharge

variable {S : Type*} [CommSemiring S]
variable {a b c : ℕ}

abbrev Slots (K E : Fin a → ℕ) := Σ g : Fin a, Fin (K g) × Fin (E g)

def jointProj {K E : Fin a → ℕ}
    (P : ∀ g, Fin (K g) → Fin b → S)
    (Q : ∀ g, Fin (E g) → Fin c → S) :
    ((Fin a × Fin b × Fin c) → S) →ₗ[S] (Slots K E → S) where
  toFun H i := ∑ j : Fin b, ∑ k : Fin c,
    (P i.1 i.2.1 j*Q i.1 i.2.2 k)*H (i.1,j,k)
  map_add' H L := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t H := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ac_rfl

/-- Evaluate different receiver projections on a single product
tensor. This uses only distributivity of two finite sums. -/
theorem proj_product {K E : Fin a → ℕ}
    (P : ∀ g, Fin (K g) → Fin b → S)
    (Q : ∀ g, Fin (E g) → Fin c → S)
    (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) (i : Slots K E) :
    jointProj P Q (fun p => x p.1*(y p.2.1*z p.2.2)) i =
      x i.1*((∑ j, P i.1 i.2.1 j*y j)*(∑ k, Q i.1 i.2.2 k*z k)) := by
  change (∑ j : Fin b, ∑ k : Fin c,
      (P i.1 i.2.1 j*Q i.1 i.2.2 k)*(x i.1*(y j*z k))) = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

#print axioms jointProj
#print axioms proj_product
end RectangularH3.Centered.AmbientCharge
