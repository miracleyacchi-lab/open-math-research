import Mathlib.LinearAlgebra.Prod

/-! The kernel of one genuine appended base row in HIGHER §3.
Start with q = the residual D₀ projection for the h-th row.
For each subsequent intermediate row take q = 0.  The old-coordinate
correction is a linear function of the new row; the map below expresses
that correction on the literal row tuple. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap

variable {K U V Q D : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] [AddCommGroup D] [Module K D]

def higherAppendMap207 (f : U →ₗ[K] Q) (correction : V →ₗ[K] U) (q : V →ₗ[K] D) :
    (U × V) →ₗ[K] (Q × D) :=
  ((f.comp (LinearMap.fst K U V)) + (f.comp correction).comp (LinearMap.snd K U V)).prod
    (q.comp (LinearMap.snd K U V))

theorem higherAppendMap_apply207
    (f : U →ₗ[K] Q) (correction : V →ₗ[K] U) (q : V →ₗ[K] D) (uv : U × V) :
    higherAppendMap207 f correction q uv = (f (uv.1 + correction uv.2), q uv.2) := by
  simp [higherAppendMap207, map_add]

/-- There is no dimension or genericity hypothesis in the kernel
calculation. The second summand lifts as a graph, with the same new-row
coordinate; thus splitting the exact kernel does not choose new marks. -/
def higherAppendKernel207
    (f : U →ₗ[K] Q) (correction : V →ₗ[K] U) (q : V →ₗ[K] D) :
    LinearMap.ker (higherAppendMap207 f correction q) ≃ₗ[K] (LinearMap.ker f × LinearMap.ker q) where
  toFun uv :=
    (⟨uv.val.1 + correction uv.val.2, by
        have hz := LinearMap.mem_ker.mp uv.property
        rw [higherAppendMap_apply207] at hz
        exact congrArg Prod.fst hz⟩,
      ⟨uv.val.2, by
        have hz := LinearMap.mem_ker.mp uv.property
        rw [higherAppendMap_apply207] at hz
        exact congrArg Prod.snd hz⟩)
  invFun xy := ⟨(xy.1.val - correction xy.2.val, xy.2.val), by
    apply LinearMap.mem_ker.mpr
    rw [higherAppendMap_apply207]
    simp only [sub_add_cancel]
    exact Prod.ext (LinearMap.mem_ker.mp xy.1.property) (LinearMap.mem_ker.mp xy.2.property)⟩
  left_inv uv := by
    apply Subtype.ext
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv xy := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    exact sub_add_cancel _ _
  map_add' uv tv := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    change (uv.val.1 + tv.val.1) + correction (uv.val.2 + tv.val.2) =
      (uv.val.1 + correction uv.val.2) + (tv.val.1 + correction tv.val.2)
    rw [map_add, add_add_add_comm]
  map_smul' t uv := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    change t • uv.val.1 + correction (t • uv.val.2) =
      t • (uv.val.1 + correction uv.val.2)
    rw [map_smul, smul_add]

/-- Joint onto statement for the literal enlarged quotient. -/
theorem higherAppendOnto207 (f : U →ₗ[K] Q) (correction : V →ₗ[K] U) (q : V →ₗ[K] D)
    (hf : Function.Surjective f) (hq : Function.Surjective q) :
    Function.Surjective (higherAppendMap207 f correction q) := by
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := hf a
  obtain ⟨v,hv⟩ := hq b
  refine ⟨(u - correction v,v),?_⟩
  rw [higherAppendMap_apply207]
  exact Prod.ext ((congrArg f (sub_add_cancel _ _)).trans hu) hv

#print axioms higherAppendKernel207
#print axioms higherAppendOnto207
end RectangularH3.FortyEight.SmallWide
