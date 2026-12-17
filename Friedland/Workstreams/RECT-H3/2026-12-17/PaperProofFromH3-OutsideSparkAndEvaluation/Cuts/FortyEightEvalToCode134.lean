import CorrelatedEvaluationArchive133
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Products evaluated on the genuine surviving support of one code
word inject into the dimension bound for the literal multiplied code.
Only the actual per-owner generator agreement is used. -/
namespace RectangularH3.FortyEight
open scoped BigOperators Pointwise
open Module Submodule Set
noncomputable section
variable {K X I J : Type*} [Field K] [AddCommGroup X] [Module K X] [Fintype I]
variable {n : ℕ}

/-- Divide by a fixed word only at retained coordinates. -/
def restrictDivide134 (s : J ↪ I) (w : I → K) : (I → K) →ₗ[K] (J → K) where
  toFun x j := x (s j) / w (s j)
  map_add' x y := by funext j; exact add_div _ _ _
  map_smul' a x := by
    funext j
    change (a*x (s j))/w (s j) = a*(x (s j)/w (s j))
    rw [mul_div_assoc]

def localEval134 (z : I → X) (s : J ↪ I) : (X → K) →ₗ[K] (J → K) where
  toFun f j := f (z (s j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
private theorem pointwise_product_mem134 {T : Type*} [Fintype T] (D : T → Submodule K (I → K))
    (f : T → I → K) (hf : ∀ i, f i ∈ D i) :
    (∏ i, f i) ∈ ∏ i, D i := by
  classical
  suffices ∀ t : Finset T, (∏ i ∈ t, f i) ∈ ∏ i ∈ t, D i by exact this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (hf i) ih

omit [Fintype I] in
theorem surviving_product_to_code134
    (cut : Fin n → Submodule K (Dual K X)) (D : Fin n → Submodule K (I → K))
    (W : Submodule K (I → K)) (w : I → K) (hw : w ∈ W)
    (s : J ↪ I) (z : I → X) (hs : ∀ j, w (s j) ≠ 0)
    (hcol : ∀ t (g : cut t), ∃ u ∈ D t, ∀ j, u (s j) = g.val (z (s j))) :
    (productSpace cut).map (localEval134 z s) ≤
        ((∏ t, D t)*W).map (restrictDivide134 s w) := by
  unfold productSpace
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,⟨g,rfl⟩,rfl⟩
  choose u hu he using (fun t => hcol t (g t))
  refine ⟨(∏ t, u t)*w,Submodule.mul_mem_mul (pointwise_product_mem134 D u hu) hw,?_⟩
  funext j
  change ((∏ t, u t) (s j)*w (s j))/w (s j) = ∏ t, (g t).val (z (s j))
  rw [mul_div_cancel_right₀ _ (hs j),Finset.prod_apply]
  exact Finset.prod_congr rfl (fun t _ => he t j)

theorem surviving_product_rank134
    (cut : Fin n → Submodule K (Dual K X)) (D : Fin n → Submodule K (I → K))
    (W : Submodule K (I → K)) (w : I → K) (hw : w ∈ W)
    (s : J ↪ I) (z : I → X) (hs : ∀ j, w (s j) ≠ 0)
    (hcol : ∀ t (g : cut t), ∃ u ∈ D t, ∀ j, u (s j) = g.val (z (s j))) :
    finrank K ((productSpace cut).map (localEval134 z s)) ≤ finrank K ((∏ t, D t)*W) := by
  let L := restrictDivide134 s w
  let U := (∏ t, D t)*W
  let _ : Finite J := Finite.of_injective s s.injective
  let _ : Fintype J := Fintype.ofFinite J
  exact (Submodule.finrank_mono (surviving_product_to_code134 cut D W w hw s z hs hcol)).trans
    (Submodule.finrank_map_le L U)

#print axioms surviving_product_to_code134
#print axioms surviving_product_rank134
end
end RectangularH3.FortyEight
