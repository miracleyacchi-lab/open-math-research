import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.LowDeficit

/-- HIGHER §3 / (5), per-row part of the actual slot allocation.
The first k cells of each row are reserved for its k transverse
products; the unused cells take exactly the remaining base directions. -/
theorem higher_extra_products_fit {a p k t T : ℕ}
    (hp : 1 ≤ p) (hpa : p ≤ a) (_hk : k ≤ T)
    (hmark : t ≤ (p-1)*k)
    (hbudget : (a-1)*k-t ≤ (a-p)*T) :
    (p-1)*k-t ≤ (a-p)*(T-k) := by
  have heq : a-1 = (a-p)+(p-1) := by omega
  rw [heq, Nat.add_mul, Nat.add_sub_assoc hmark] at hbudget
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Explicit disjoint placements for the non-transverse products into
the unused slots, with no global-to-local capacity assumption. -/
def higherExtraRowSlot {a p k t T : ℕ}
    (hp : 1 ≤ p) (hpa : p ≤ a) (hk : k ≤ T)
    (hmark : t ≤ (p-1)*k)
    (hbudget : (a-1)*k-t ≤ (a-p)*T) :
    Fin ((p-1)*k-t) ↪ Fin (a-p) × Fin (T-k) where
  toFun j := finProdFinEquiv.symm (Fin.castLE
    (higher_extra_products_fit hp hpa hk hmark hbudget) j)
  inj' := fun _ _ hj => Fin.ext (congrArg (fun z : Fin ((a-p)*(T-k)) => z.val) (finProdFinEquiv.symm.injective hj))

/-- Slot j uses h distinct coordinates of the original width, on every
spare row. This is the actual hT≤B bound, with a constructive embedding. -/
def higherWidthSlots (B h : ℕ) : (Fin (B/h) × Fin h) ↪ Fin B where
  toFun pair := Fin.castLE (Nat.div_mul_le_self B h) (finProdFinEquiv pair)
  inj' := fun _ _ he => finProdFinEquiv.injective (Fin.ext (congrArg (fun z : Fin B => z.val) he))

#print axioms higher_extra_products_fit
#print axioms higherExtraRowSlot
#print axioms higherWidthSlots
end RectangularH3.LowDeficit
