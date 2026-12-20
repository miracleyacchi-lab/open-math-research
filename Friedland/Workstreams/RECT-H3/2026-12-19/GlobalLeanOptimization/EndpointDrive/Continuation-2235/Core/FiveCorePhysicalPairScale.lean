import FiveCorePhysicalPairEvaluation

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators
variable {G : Type*} [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

/-- Changing the free scalar of the fixed pivot quotient leaves the
literal check injective: the omitted coordinate rows do not scale, and
the second, first, and selected rows scale by the same nonzero scalar. -/
theorem physicalPair_scale_inj
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop) (s t : G)
    (d : G → ℂ) (hd : d t ≠ 0)
    (hi : Function.Injective (physicalPairMatrix x y F selected s t).mulVec) :
    Function.Injective (physicalPairMatrix x y (fun g => d g • F g) selected s t).mulVec := by
  classical
  let weight : PhysicalPairRow a (n s) (n t) (r s) (h t) → ℂ
    | .omitted _ _ _ => 1
    | _ => d t
  have hweight (i : PhysicalPairRow a (n s) (n t) (r s) (h t)) : weight i ≠ 0 := by
    cases i <;> simp [weight,hd]
  have hrow (i : PhysicalPairRow a (n s) (n t) (r s) (h t))
      (j : Fin (r s) × Fin (h t)) :
      physicalPairMatrix x y (fun g => d g • F g) selected s t i j =
        weight i * physicalPairMatrix x y F selected s t i j := by
    rcases j with ⟨ν,k⟩
    cases i with
    | snd u j =>
      by_cases H : ν=u <;> simp [physicalPairMatrix,weight,H,Matrix.smul_mulVec]
    | fst u i =>
      by_cases H : t=s
      · subst t
        by_cases V : ν=u <;> simp [physicalPairMatrix,weight,V,Matrix.smul_mulVec]
      · simp [physicalPairMatrix,weight,H]
    | omitted i j l => simp [physicalPairMatrix,weight]
    | chosen i j l =>
      by_cases H : selected i
      · simp only [physicalPairMatrix,weight,H,if_true,Matrix.smul_apply,smul_eq_mul]
        ring
      · simp [physicalPairMatrix,weight,H]
  intro u v huv
  apply hi
  funext row
  have H := congrFun huv row
  change (∑ j, physicalPairMatrix x y (fun g => d g • F g) selected s t row j * u j) =
    ∑ j, physicalPairMatrix x y (fun g => d g • F g) selected s t row j * v j at H
  simp only [hrow, mul_assoc, ← Finset.mul_sum] at H
  exact mul_left_cancel₀ (hweight row) H

#print axioms physicalPair_scale_inj
end RectangularH3.FiveCorePoles.Cotangent
