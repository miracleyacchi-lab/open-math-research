import FiveCoreOriginalDifferentialCriterion
import Mathlib.Data.Matrix.Block

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

variable {G : Type*} [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

/-- Columns in one physical group are extended by zero, not mixed. -/
def groupVector (s : G) (v : Fin (n s) → ℂ) : (Σ s, Fin (n s)) → ℂ
  | ⟨g,j⟩ => if e : g=s then v (e ▸ j) else 0

@[simp] theorem groupVector_same (s : G) (v : Fin (n s) → ℂ) (j : Fin (n s)) :
    groupVector s v ⟨s,j⟩ = v j := by simp [groupVector]

theorem groupVector_other {s t : G} (e : t ≠ s)
    (v : Fin (n s) → ℂ) (j : Fin (n t)) :
    groupVector s v ⟨t,j⟩ = 0 := by simp [groupVector,e]

/-- The original physical quotient is block diagonal in the second-axis
labels, and all group components keep the same first-axis label i. -/
def physicalBlockQuotient
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ) :
    Matrix (Σ s, Fin (h s)) (Fin a × (Σ s, Fin (n s))) ℂ :=
  fun ⟨s,k⟩ (i,⟨t,v⟩) => if e : t=s then F s k (i,e ▸ v) else 0

@[simp] theorem physicalBlockQuotient_same
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (s : G) (k : Fin (h s)) (i : Fin a) (v : Fin (n s)) :
    physicalBlockQuotient F ⟨s,k⟩ (i,⟨s,v⟩) = F s k (i,v) := by
  simp [physicalBlockQuotient]

theorem physicalBlockQuotient_other
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    {s t : G} (e : t ≠ s) (k : Fin (h s)) (i : Fin a) (v : Fin (n t)) :
    physicalBlockQuotient F ⟨s,k⟩ (i,⟨t,v⟩) = 0 := by
  simp [physicalBlockQuotient,e]

/-- Same physical target image: a product supported in group s has
quotient coordinates only in s, and there they are the literal F_s image. -/
theorem physical_product_image [Fintype G]
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (s : G) (u : Fin a → ℂ) (v : Fin (n s) → ℂ)
    (t : G) (k : Fin (h t)) :
    (physicalBlockQuotient F *ᵥ (fun j => u j.1 * groupVector s v j.2)) ⟨t,k⟩ =
      groupVector s (F s *ᵥ (fun j => u j.1 * v j.2)) ⟨t,k⟩ := by
  classical
  change (∑ j : Fin a × (Σ s, Fin (n s)),
    physicalBlockQuotient F ⟨t,k⟩ j * (u j.1 * groupVector s v j.2)) = _
  rw [Fintype.sum_prod_type]
  by_cases e : t=s
  · subst t
    rw [groupVector_same]
    change _ = ∑ j : Fin a × Fin (n s), F s k j * (u j.1 * v j.2)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single s]
    · simp only [physicalBlockQuotient_same,groupVector_same]
    · intro g _ hg
      exact Finset.sum_eq_zero (fun j _ => by
        simp [physicalBlockQuotient_other F hg])
    · simp
  · rw [groupVector_other e]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.univ_sigma_univ,Finset.sum_sigma]
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hg : g=s
    · subst g
      simp [physicalBlockQuotient_other F (Ne.symm e)]
    · simp [groupVector_other hg]

/-- The four original FIVECORE/POLES equation families for an ordered
source/target pair, using the actual F_t and the actual β coordinates. -/
def PhysicalPairChecks
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop) (s t : G)
    (β : Matrix (Fin (r s)) (Fin (h t)) ℂ) : Prop :=
  (∀ v j, β.row v ⬝ᵥ (F t *ᵥ (fun i : Fin a × Fin (n t) =>
    x s v i.1 * (Pi.single j 1 : Fin (n t) → ℂ) i.2)) = 0) ∧
  (∀ i, ¬selected i → ∀ j k, (∑ v, x s v i*y s v j*β v k)=0) ∧
  (∀ i, selected i → ∀ j l,
    (∑ v, x s v i*y s v j*(∑ k, β v k * F t k (i,l)))=0) ∧
  (∀ e : t=s, ∀ v i, β.row v ⬝ᵥ (F t *ᵥ (fun j : Fin a × Fin (n t) =>
    (Pi.single i 1 : Fin a → ℂ) j.1 * y s v (e ▸ j.2)))=0)

omit [DecidableEq G] in
/-- Ordered-pair test consumption in the actual shared configuration.
No independently chosen block records are substituted into this step. -/
theorem physical_blocks_cotangent_zero
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop)
    (tests : ∀ s t β, PhysicalPairChecks x y F selected s t β → β = 0)
    (β : Matrix (Σ s,Fin (r s)) (Σ s,Fin (h s)) ℂ)
    (hchecks : ∀ s t, PhysicalPairChecks x y F selected s t (fun i j => β ⟨s,i⟩ ⟨t,j⟩)) :
    β = 0 := by
  apply Matrix.ext
  rintro ⟨s,i⟩ ⟨t,j⟩
  exact congrFun (congrFun (tests s t _ (hchecks s t)) i) j

#print axioms physical_product_image
#print axioms physical_blocks_cotangent_zero
end RectangularH3.FiveCorePoles.Cotangent
