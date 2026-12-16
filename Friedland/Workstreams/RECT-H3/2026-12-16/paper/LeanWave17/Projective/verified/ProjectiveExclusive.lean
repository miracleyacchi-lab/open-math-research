import ProjectiveBlockChart

/-! First-owner motions and the displacement of a single second mark
towards a receiving column genuinely land in that output only. The basis
inverse does not silently couple these output components. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K X C I : Type*} [Field K] [Fintype X] [Fintype C] [Fintype I]
  [DecidableEq C] [DecidableEq I] {D : C → Type*}

theorem quotient_entry (F : ∀ j,Matrix (D j) X K) (j : C) (d : D j) (z : X×C) :
    blockQuotient F ⟨j,d⟩ z = if j=z.2 then F j d z.1 else 0 := by
  change blockDiagonal' F ⟨j,d⟩ ⟨z.2,z.1⟩ = _
  by_cases h : j=z.2
  · rcases z with ⟨z,k⟩
    change j=k at h
    subst k
    rw [if_pos rfl,blockDiagonal'_apply_eq]
  · rw [if_neg h,blockDiagonal'_apply_ne _ _ _ h]

/-- Exact value after sending one product to one second coordinate. -/
theorem product_target (F : ∀ j,Matrix (D j) X K) (x : X→K) (l j : C) (d : D j) :
    (blockQuotient F *ᵥ product x (Pi.single l 1)) ⟨j,d⟩ =
    if j=l then (F j *ᵥ x) d else 0 := by
  rw [mulVec_apply_eq_sum,Fintype.sum_prod_type]
  have hh (z : X) : (∑ k, blockQuotient F ⟨j,d⟩ (z,k) * product x (Pi.single l 1) (z,k)) =
      blockQuotient F ⟨j,d⟩ (z,l) * x z := by
    rw [Finset.sum_eq_single l]
    · simp [product]
    · intro i _ hi
      simp [product,hi]
    · simp
  simp_rw [hh,quotient_entry]
  by_cases h : j=l <;> simp [h,Matrix.mulVec_apply_eq_sum]

def singleColumn (i : I) (v : I→K) : Matrix I I K :=
  of fun z j => if j=i then v z else 0

theorem singleColumn_action {W : Type*} (Q : Matrix W I K) (i : I) (v : I→K)
    (d : W) (j : I) :
    (Q*singleColumn i v) d j = if j=i then (Q*ᵥv) d else 0 := by
  by_cases h : j=i <;> simp [Matrix.mul_apply,Matrix.mulVec_apply_eq_sum,singleColumn,h]

/-- Neither the quotient numerator's common scalar nor the right
inverse basis chart causes cross-talk between targets. -/
theorem moving_target_zero [DecidableEq X]
    (F : ∀ j,Matrix (D j) X K) (J : Matrix (X×C) (X×C) K)
    (i : X×C) (x : X→K) (l j : C) (h : j≠l) (d : D j) :
    ∀ k, (-(blockQuotient F * singleColumn i (product x (Pi.single l 1)) * J)) ⟨j,d⟩ k=0 := by
  intro k
  have hh := product_target F x l j d
  rw [if_neg h] at hh
  rw [Matrix.neg_apply,Matrix.mul_apply]
  simp [singleColumn_action,hh]

/-- Coordinate change on an anchor, sending the functional ψ into
receiving axis l of the second coordinate. -/
def receivingGauge [DecidableEq X] (l : C) (a : X) (ψ : C→K) :
    Matrix (X×C) (X×C) K :=
  of fun z t => if z=(a,l) ∧ t.1=a then ψ t.2 else 0

theorem receivingGauge_fixes [DecidableEq X] (l : C) (a : X) (ψ y : C→K) (b : X)
    (h : ∑ j, ψ j*y j=0) :
    receivingGauge l a ψ *ᵥ product (Pi.single b 1) y = 0 := by
  funext z
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  by_cases he : z=(a,l)
  · subst z
    simp only [receivingGauge,Matrix.of_apply,eq_self,true_and,product,ite_mul,zero_mul]
    simp_rw [← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases hab : a=b
    · simpa [Pi.single_apply,hab] using h
    · simp [hab]
  · simp [receivingGauge,he]

theorem gauge_target_zero [DecidableEq X] (F : ∀ j,Matrix (D j) X K)
    (l j : C) (h : j≠l) (a : X) (ψ : C→K) (d : D j) (z : X×C) :
    (blockQuotient F * receivingGauge l a ψ) ⟨j,d⟩ z = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases he : t=(a,l)
  · subst t
    simp [quotient_entry,h]
  · simp [receivingGauge,he]

#print axioms product_target
#print axioms moving_target_zero
#print axioms receivingGauge_fixes
#print axioms gauge_target_zero
end
end RectangularH3.Projective
