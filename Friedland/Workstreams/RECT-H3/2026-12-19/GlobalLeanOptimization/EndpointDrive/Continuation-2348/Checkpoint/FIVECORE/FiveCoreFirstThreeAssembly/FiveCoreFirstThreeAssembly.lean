import FiveCoreFirstThreePhysical
import FiveCoreSharedPhysicalExact

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {B H : ℕ} {n h : G → ℕ}

private def assembledFirstThree
    (F : ∀ g, Matrix (Fin (h g)) (Fin 6 × Fin (n g)) ℂ) :
    Matrix (Σ g, Fin (h g)) (Fin 3 × (Σ g, Fin (n g))) ℂ :=
  (physicalBlockQuotient F).submatrix id (fun (i,j) => (Fin.castLE (by decide : 3 ≤ 6) i,j))

private theorem assembledFirstThree_at
    (F : ∀ g, Matrix (Fin (h g)) (Fin 6 × Fin (n g)) ℂ)
    (v : Fin 3 × (Σ g, Fin (n g)) → ℂ) (s : G) (k : Fin (h s)) :
    (assembledFirstThree F *ᵥ v) ⟨s,k⟩ =
      (physicalFirstThreeRows (F s) *ᵥ (fun (i,j) => v (i,⟨s,j⟩))) k := by
  classical
  change (∑ j : Fin 3 × (Σ g, Fin (n g)),
      physicalBlockQuotient F ⟨s,k⟩ (Fin.castLE (by decide : 3 ≤ 6) j.1,j.2) * v j) =
    ∑ j : Fin 3 × Fin (n s), F s k (Fin.castLE (by decide : 3 ≤ 6) j.1,j.2) * v (j.1,⟨s,j.2⟩)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single s]
  · simp only [physicalBlockQuotient_same]
  · intro t _ ht
    exact Finset.sum_eq_zero (fun j _ => by rw [physicalBlockQuotient_other F ht,zero_mul])
  · simp

/-- Onto simultaneously across the first three exact physical rows
of the SAME quotient, the condition needed by the three-slot lift. -/
theorem original_firstThree_onto
    (F : ∀ g, Matrix (Fin (h g)) (Fin 6 × Fin (n g)) ℂ)
    (eB : Fin B ≃ Σ g, Fin (n g)) (eH : Fin H ≃ Σ g, Fin (h g))
    (hlocal : ∀ g, Function.Surjective (physicalFirstThreeRows (F g)).mulVec) :
    Function.Surjective (physicalFirstThreeRows ((physicalBlockQuotient F).submatrix eH
      ((Equiv.refl (Fin 6)).prodCongr eB))).mulVec := by
  classical
  let e := (Equiv.refl (Fin 3)).prodCongr eB
  intro v
  choose z hz using fun g => hlocal g (fun k => v (eH.symm ⟨g,k⟩))
  let u : Fin 3 × (Σ g, Fin (n g)) → ℂ := fun (i,j) => z j.1 (i,j.2)
  refine ⟨u ∘ e,?_⟩
  change (assembledFirstThree F).submatrix eH e *ᵥ (u ∘ e) = v
  rw [Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e) ∘ e.symm = u := by funext j; simp
  rw [hu]
  funext k
  change (assembledFirstThree F *ᵥ u) (eH k) = v k
  cases h : eH k with
  | mk s l =>
    rw [assembledFirstThree_at]
    have HE := congrFun (hz s) l
    change (physicalFirstThreeRows (F s) *ᵥ z s) l = _ at HE
    change (physicalFirstThreeRows (F s) *ᵥ z s) l = _
    rw [HE,← h,eH.symm_apply_apply]

#print axioms original_firstThree_onto
end RectangularH3.FiveCorePoles.Cotangent
