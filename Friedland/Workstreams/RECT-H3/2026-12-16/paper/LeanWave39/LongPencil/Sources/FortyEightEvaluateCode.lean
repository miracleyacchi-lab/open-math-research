import FortyEightMixedProducts
import FortyEightStrictOwner

/-! Actual evaluation of the cut product space on a supported set.
Singular diagonal entries off the selected set are left untouched. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  {b n : ℕ}

def evalLinear (x : I → V) : Dual K V →ₗ[K] (I → K) where
  toFun f i := f (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalSet (x : I → V) (s : Finset I) : (V → K) →ₗ[K] (s → K) where
  toFun f i := f (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def divideWord (w : I → K) (s : Finset I) : (I → K) →ₗ[K] (s → K) where
  toFun f i := f i / w i
  map_add' u v := by ext; exact add_div _ _ _
  map_smul' c u := by ext; exact mul_div_assoc _ _ _

def diagonals (x : I → V) (F : Fin b → Submodule K (Dual K V)) :
    Fin b → Submodule K (I → K) := fun j => (F j).map (evalLinear x)

theorem product_mem_cols (D : Fin n → Submodule K (I → K)) (u : Fin n → I → K)
    (h : ∀ i, u i ∈ D i) (s : Finset (Fin n)) :
    (∏ i ∈ s, u i) ∈ ∏ i ∈ s, D i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Submodule.mem_one]
    exact ⟨1, map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (h i) ih

/-- The evaluation rank in MIXED_GROWTH (8) is a lower bound for
the actual tuple rank. No inverse is taken at a vanishing coordinate. -/
theorem eval_le_tupleRank [Fintype I] (x : I → V)
    (F : Fin b → Submodule K (Dual K V)) (W : Submodule K (I → K))
    (t : Fin n → Fin b) (s : Finset I) (w : I → K) (hw : w ∈ W)
    (hne : ∀ i ∈ s, w i ≠ 0) :
    dimR ((productSpace (fun i => F (t i))).map (evalSet x s)) ≤
      tupleRank (diagonals x F) W t := by
  let U := (∏ i, diagonals x F (t i)) * W
  have h : (productSpace (fun i => F (t i))).map (evalSet x s) ≤
      U.map (divideWord w s) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    let u (i : Fin n) := evalLinear x (g i).val
    have hm : ∀ i, u i ∈ diagonals x F (t i) := fun i =>
      Submodule.mem_map.mpr ⟨_,(g i).property,rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨_, Submodule.mul_mem_mul (product_mem_cols _ u hm Finset.univ) hw, ?_⟩
    ext i
    change ((∏ j, u j) i.val * w i.val) / w i.val = ∏ j, (g j).val (x i.val)
    rw [mul_div_cancel_right₀ _ (hne i.val i.property), Finset.prod_apply]
    rfl
  exact Nat.cast_le.mpr ((Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ U))

open Classical in
def codeSupport [Fintype I] (W : Submodule K (I → K)) : Finset I :=
  Finset.univ.filter fun i => ∃ w ∈ W, w i ≠ 0

/-- One actual word is supported on the full support of the subcode. -/
theorem exists_codeword [Fintype I] [Infinite K] (W : Submodule K (I → K)) :
    ∃ w ∈ W, ∀ i ∈ codeSupport W, w i ≠ 0 := by
  classical
  let p (i : codeSupport W) := LinearMap.ker ((LinearMap.proj i.val : (I → K) →ₗ[K] K).domRestrict W)
  have hp (i : codeSupport W) : p i ≠ ⊤ := by
    intro h
    obtain ⟨w, hw, hn⟩ := (Finset.mem_filter.mp i.property).2
    have hm : (⟨w, hw⟩ : W) ∈ p i := h.symm ▸ Submodule.mem_top
    exact hn (LinearMap.mem_ker.mp hm)
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨w, w.property, fun i hi h => hw ⟨i, hi⟩ (LinearMap.mem_ker.mpr h)⟩

#print axioms eval_le_tupleRank
#print axioms exists_codeword
end
end RectangularH3.FortyEight
