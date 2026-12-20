import FiveCorePhysicalBlockReadback

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

theorem sum_groupVector_right (s : G) (v : Fin (h s) → ℂ)
    (f : (Σ t, Fin (h t)) → ℂ) :
    (∑ k, f k*groupVector s v k) = ∑ k, f ⟨s,k⟩*v k := by
  classical
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single s]
  · simp only [groupVector_same]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro i _
    rw [groupVector_other ht,mul_zero]
  · simp

/-- Restriction to one source group is exact because the original second
coordinate y is supported only on its own physical columns. -/
theorem sum_source_support (s : G) (j : Fin (n s))
    (x : ∀ t, Fin (r t) → ℂ) (y : ∀ t, Fin (r t) → Fin (n t) → ℂ)
    (c : (Σ t, Fin (r t)) → ℂ) :
    (∑ v : (Σ t, Fin (r t)), x v.1 v.2*groupVector v.1 (y v.1 v.2) ⟨s,j⟩*c v) =
      ∑ v, x s v*y s v j*c ⟨s,v⟩ := by
  classical
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single s]
  · simp only [groupVector_same]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro i _
    rw [groupVector_other (Ne.symm ht),mul_zero,zero_mul]
  · simp

theorem sum_target_support (t : G) (i : Fin a) (v : Fin (n t))
    (F : ∀ g, Matrix (Fin (h g)) (Fin a × Fin (n g)) ℂ)
    (f : (Σ g, Fin (h g)) → ℂ) :
    (∑ k, f k*physicalBlockQuotient F k (i,⟨t,v⟩)) =
      ∑ k, f ⟨t,k⟩*F t k (i,v) := by
  classical
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single t]
  · simp only [physicalBlockQuotient_same]
  · intro g _ hg
    apply Finset.sum_eq_zero
    intro k _
    rw [physicalBlockQuotient_other F (Ne.symm hg),mul_zero]
  · simp

/-- Read the four literal physical global equations at an ordered
source/target pair. On the first-variable row only t=s is a test, as in
the original FIVECORE matrix; no spurious cross first-arm is required. -/
theorem original_block_pair_readback
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop)
    (β : Matrix (Σ s,Fin (r s)) (Σ s,Fin (h s)) ℂ)
    (hY : ∀ (v : Σ s,Fin (r s)) t (j : Fin (n t)),
      β.row v ⬝ᵥ (physicalBlockQuotient F *ᵥ (fun i : Fin a × (Σ s,Fin (n s)) =>
        x v.1 v.2 i.1 * groupVector t (Pi.single j 1 : Fin (n t) → ℂ) i.2)) = 0)
    (hX : ∀ (v : Σ s,Fin (r s)) (i : Fin a),
      β.row v ⬝ᵥ (physicalBlockQuotient F *ᵥ (fun j : Fin a × (Σ s,Fin (n s)) =>
        (Pi.single i 1 : Fin a → ℂ) j.1 * groupVector v.1 (y v.1 v.2) j.2)) = 0)
    (hOff : ∀ i, ¬selected i → ∀ j k,
      (∑ v : (Σ s,Fin (r s)), x v.1 v.2 i*groupVector v.1 (y v.1 v.2) j*β v k)=0)
    (hOn : ∀ i, selected i → ∀ j l,
      (∑ v : (Σ s,Fin (r s)), x v.1 v.2 i*groupVector v.1 (y v.1 v.2) j*
        (∑ k, β v k * physicalBlockQuotient F k (i,l)))=0) :
    ∀ s t, PhysicalPairChecks x y F selected s t (fun i j => β ⟨s,i⟩ ⟨t,j⟩) := by
  intro s t
  refine ⟨?_,?_,?_,?_⟩
  · intro v j
    have H := hY ⟨s,v⟩ t j
    have hE :
        physicalBlockQuotient F *ᵥ (fun i : Fin a × (Σ s,Fin (n s)) =>
          x s v i.1 * groupVector t (Pi.single j 1 : Fin (n t) → ℂ) i.2) =
        groupVector t (F t *ᵥ (fun i => x s v i.1*(Pi.single j 1 : Fin (n t) → ℂ) i.2)) := by
      funext p
      rcases p with ⟨g,k⟩
      exact physical_product_image F t _ _ g k
    rw [hE] at H
    change (∑ k, β ⟨s,v⟩ k * _) = 0 at H
    rw [sum_groupVector_right] at H
    exact H
  · intro i hi j k
    have H := hOff i hi ⟨s,j⟩ ⟨t,k⟩
    rw [sum_source_support s j (fun g v => x g v i) y (fun v => β v ⟨t,k⟩)] at H
    exact H
  · intro i hi j l
    have H := hOn i hi ⟨s,j⟩ ⟨t,l⟩
    rw [sum_source_support s j (fun g v => x g v i) y
      (fun v => ∑ k, β v k * physicalBlockQuotient F k (i,⟨t,l⟩))] at H
    have htarget (v : Fin (r s)) := sum_target_support t i l F (fun k => β ⟨s,v⟩ k)
    simp_rw [htarget] at H
    exact H
  · intro e
    subst t
    intro v i
    have H := hX ⟨s,v⟩ i
    have hE :
        physicalBlockQuotient F *ᵥ (fun j : Fin a × (Σ s,Fin (n s)) =>
          (Pi.single i 1 : Fin a → ℂ) j.1 * groupVector s (y s v) j.2) =
        groupVector s (F s *ᵥ (fun j : Fin a × Fin (n s) =>
          (Pi.single i 1 : Fin a → ℂ) j.1 * y s v j.2)) := by
      funext p
      rcases p with ⟨g,k⟩
      exact physical_product_image F s _ _ g k
    rw [hE] at H
    change (∑ k, β ⟨s,v⟩ k * _) = 0 at H
    rw [sum_groupVector_right] at H
    exact H

#print axioms original_block_pair_readback
end RectangularH3.FiveCorePoles.Cotangent
