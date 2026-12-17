import FortyEightCutTriangular132
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Integer form of the correlated-cut rank bound in FORTYEIGHT §3.
This uses a supplied echelon basis for each actual cut; it places no
independence hypothesis on the cuts themselves. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section
variable {K V : Type*} [Field K] [CommRing V] [Algebra K V]
variable {n q A : ℕ}

theorem cut_product_rank_loss132 (parent : Fin (n+1) → Fin q → V)
    (lost : Fin (n+1) → Finset (Fin q))
    (coef : Fin (n+1) → Fin q → Fin q → K)
    (htri : ∀ i j k, j < k → coef i j k = 0)
    (hd : ∀ i j, j ∉ lost i → coef i j j ≠ 0)
    (hP : LinearIndependent K
      (fun j : LowIdx132 (n+1) q A => oldProduct132 parent j.val))
    (U : Submodule K V) [Module.Finite K U]
    (hmem : ∀ j : KeptIdx132 A lost, cutProduct132 parent coef j.val ∈ U) :
    (lowChoices132 (n+1) q A).card ≤
      Module.finrank K U + (lowChoices132 n q A).card * ∑ i, (lost i).card := by
  let v (j : KeptIdx132 A lost) : U := ⟨cutProduct132 parent coef j.val,hmem j⟩
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp U.subtype (cut_products_independent132 parent lost coef htri hd hP)
  have hc := hv.fintype_card_le_finrank
  rw [Fintype.card_coe] at hc
  exact (arbitrary_cut_loss132 lost).trans (Nat.add_le_add_right hc _)

#print axioms cut_product_rank_loss132
end
end RectangularH3.FortyEight
