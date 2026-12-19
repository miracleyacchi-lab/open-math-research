import FortyEightGrowthIterate
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Two linear-algebra steps in the passage from an actual incidence
rank to a sum of column ranks. No genericity assumptions. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Pointwise
noncomputable section
variable {K I J T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype T]

omit [Fintype I] in
/-- Rank comparison via restriction of coordinate forms to the row
space. This avoids importing the heavier generic matrix-rank API. -/
theorem coordinate_rank_le (M : Matrix I J K) :
    finrank K (Submodule.span K (Set.range M.col)) ≤
      finrank K (Submodule.span K (Set.range M.row)) := by
  let V := Submodule.span K (Set.range M.row)
  let r (i : I) : V := ⟨M.row i,Submodule.subset_span ⟨i,rfl⟩⟩
  let p : Dual K V →ₗ[K] (I → K) := {
    toFun := fun g i => g (r i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : Submodule.span K (Set.range M.col) ≤ LinearMap.range p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨(LinearMap.proj j).domRestrict V,rfl⟩
  apply (Submodule.finrank_mono h).trans
  have he := LinearMap.finrank_range_le p
  rwa [Subspace.dual_finrank_eq] at he

/-- The rank of the product of two evaluation codes equals the span of
the literal row vectors of pairwise products, including zero rows. -/
theorem code_product_rank (A : Matrix I J K) (f : T → I → K) :
    finrank K ((Submodule.span K (Set.range f)) * LinearMap.range A.mulVecLin) =
      finrank K (Submodule.span K (Set.range
        (fun i : I => fun k : T × J => f k.1 i * A i k.2))) := by
  let M : Matrix I (T × J) K := Matrix.of fun i k => f k.1 i * A i k.2
  have he : Set.range f * Set.range A.col = Set.range M.col :=
    Set.image2_range (· * ·) f A.col
  rw [Matrix.range_mulVecLin, Submodule.span_mul_span, he]
  exact le_antisymm (coordinate_rank_le M) (coordinate_rank_le Mᵀ)

omit [Fintype I] in
/-- If Φ maps the generators of a single global finite-dimensional space
onto the individual generators of disjoint coordinate blocks, the sum of
their ranks is bounded by the *one* global dimension, with no multiplicity
factor. -/
theorem disjoint_blocks_le {b : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
    (Y : Submodule K E) [FiniteDimensional K Y]
    {F : Fin b → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module K (F j)]
    [∀ j, FiniteDimensional K (F j)]
    (φ : E →ₗ[K] ∀ j, F j) (row : ∀ j, I → F j)
    (h : ∀ j i, Pi.single j (row j i) ∈ Y.map φ) :
    ∑ j, finrank K (Submodule.span K (Set.range (row j))) ≤ finrank K Y := by
  classical
  let V (j : Fin b) := Submodule.span K (Set.range (row j))
  let g : (∀ j, V j) →ₗ[K] ∀ j, F j :=
    LinearMap.piMap (fun j => (V j).subtype)
  have hi : Function.Injective g := by
    intro u v huv
    funext j
    exact Subtype.ext (congrFun huv j)
  have he (j : Fin b) : V j ≤ (Y.map φ).comap (LinearMap.single K F j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h j i
  have hl : LinearMap.range g ≤ Y.map φ := by
    rintro _ ⟨u,rfl⟩
    rw [← Finset.univ_sum_single (g u)]
    exact Submodule.sum_mem _ fun j _ => he j (u j).property
  have hr := (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ Y)
  rwa [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype] at hr

#print axioms coordinate_rank_le
#print axioms code_product_rank
#print axioms disjoint_blocks_le
end
end RectangularH3.FortyEight
