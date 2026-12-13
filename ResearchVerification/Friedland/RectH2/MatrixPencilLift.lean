import ResearchVerification.Friedland.RectH2.FiniteDeformation

/-! Original b2e8c890 §5: the first nonzero finite specialization
takes place in the actual residual matrix space. Transport the
already proved projected_pencil_lift through the coordinate
linear equivalence, retaining the same cokernel and diagonal tests.
There is no assumption of arbitrary projected normal entries. -/
namespace ResearchVerification.Friedland.RectH2.MatrixPencilLift

open Matrix

/-- Literal matrix coordinates, with no permutation or loss of entries. -/
def flatten (I J : Type) : Matrix I J ℂ ≃ₗ[ℂ] (I × J → ℂ) where
  toFun M ij := M ij.1 ij.2
  invFun f i j := f (i,j)
  left_inv M := rfl
  right_inv f := by
    funext ij
    rcases ij with ⟨i,j⟩
    rfl
  map_add' M N := rfl
  map_smul' c M := rfl

section Functions
variable {I J K L : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The verified finite pencil lemma in the language of actual linear maps. -/
theorem projected_linear_pencil
    (A B : (J → ℂ) →ₗ[ℂ] (I → ℂ))
    (C₀ : (I → ℂ) →ₗ[ℂ] (K → ℂ))
    (D : (J → ℂ) →ₗ[ℂ] (L → ℂ))
    (hCA : C₀.comp A=0)
    (hbase : ∀ v : J → ℂ, A v=0 → C₀ (B v)=0 → D v=0 → v=0) :
    ∃ t : ℂ,t≠0 ∧
      ∀ v : J → ℂ,A v+t • B v=0 → D v=0 → v=0 := by
  classical
  let Am := LinearMap.toMatrix' A
  let Bm := LinearMap.toMatrix' B
  let Cm := LinearMap.toMatrix' C₀
  let Dm := LinearMap.toMatrix' D
  have hprod : Cm*Am=0 := by
    change LinearMap.toMatrix' C₀*LinearMap.toMatrix' A=0
    rw [← LinearMap.toMatrix'_comp,hCA,map_zero]
  have hbase' : ∀ v : J → ℂ,Am.mulVec v=0 →
      (Cm*Bm).mulVec v=0 → Dm.mulVec v=0 → v=0 := by
    intro v ha hc hd
    apply hbase v
    · simpa only [Am,LinearMap.toMatrix'_mulVec] using ha
    · change (LinearMap.toMatrix' C₀*LinearMap.toMatrix' B).mulVec v=0 at hc
      rw [← LinearMap.toMatrix'_comp,LinearMap.toMatrix'_mulVec,
        LinearMap.comp_apply] at hc
      exact hc
    · simpa only [Dm,LinearMap.toMatrix'_mulVec] using hd
  obtain ⟨t,ht,hi⟩ := FiniteDeformation.projected_pencil_lift
    Am Bm Cm Dm hprod hbase'
  refine ⟨t,ht,?_⟩
  intro v hv hd
  have ha : (Am+t • Bm).mulVec v=0 := by
    rw [Matrix.add_mulVec,Matrix.smul_mulVec]
    simpa only [Am,Bm,LinearMap.toMatrix'_mulVec] using hv
  have hd' : Dm.mulVec v=0 := by
    simpa only [Dm,LinearMap.toMatrix'_mulVec] using hd
  have hz : (FiniteDeformation.stack (Am+t • Bm) Dm).mulVec v=0 :=
    (FiniteDeformation.stack_zero _ _ v).mpr ⟨ha,hd'⟩
  exact hi (hz.trans (Matrix.mulVec_zero _).symm)

end Functions

section Matrices
variable {I J U V K L : Type}
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype K] [Fintype L]

/-- The first finite lift applied to matrices, not hypothetical free
normal coordinates. The three tests at zero are exactly the original
base pencil, projected repair, and shared diagonal. -/
theorem projected_matrix_pencil
    (T₀ T₁ : Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ)
    (C₀ : Matrix I J ℂ →ₗ[ℂ] (K → ℂ))
    (D : Matrix U V ℂ →ₗ[ℂ] (L → ℂ))
    (hCA : ∀ X : Matrix U V ℂ,C₀ (T₀ X)=0)
    (hbase : ∀ X : Matrix U V ℂ,T₀ X=0 →
      C₀ (T₁ X)=0 → D X=0 → X=0) :
    ∃ t : ℂ,t≠0 ∧
      ∀ X : Matrix U V ℂ,T₀ X+t • T₁ X=0 → D X=0 → X=0 := by
  let e := flatten U V
  let f := flatten I J
  let A := f.toLinearMap.comp (T₀.comp e.symm.toLinearMap)
  let B := f.toLinearMap.comp (T₁.comp e.symm.toLinearMap)
  let C := C₀.comp f.symm.toLinearMap
  let D' := D.comp e.symm.toLinearMap
  have hcomp : C.comp A=0 := by
    apply LinearMap.ext
    intro v
    change C₀ (f.symm (f (T₀ (e.symm v))))=0
    rw [f.symm_apply_apply]
    exact hCA _
  have hbase' (v : U × V → ℂ) (ha : A v=0)
      (hc : C (B v)=0) (hd : D' v=0) : v=0 := by
    change f (T₀ (e.symm v))=0 at ha
    have ha' : T₀ (e.symm v)=0 := by
      apply f.injective
      simpa only [map_zero] using ha
    change C₀ (f.symm (f (T₁ (e.symm v))))=0 at hc
    rw [f.symm_apply_apply] at hc
    change D (e.symm v)=0 at hd
    have hz := hbase (e.symm v) ha' hc hd
    apply e.symm.injective
    simpa only [map_zero] using hz
  obtain ⟨t,ht,hs⟩ := projected_linear_pencil A B C D' hcomp hbase'
  refine ⟨t,ht,?_⟩
  intro X hX hD
  have ha : A (e X)+t • B (e X)=0 := by
    change f (T₀ (e.symm (e X)))+t • f (T₁ (e.symm (e X)))=0
    rw [e.symm_apply_apply,← map_smul,← map_add,hX,map_zero]
  have hd : D' (e X)=0 := by
    change D (e.symm (e X))=0
    rw [e.symm_apply_apply]
    exact hD
  have hz := hs (e X) ha hd
  apply e.injective
  simpa only [map_zero] using hz

end Matrices

#print axioms projected_linear_pencil
#print axioms projected_matrix_pencil
end ResearchVerification.Friedland.RectH2.MatrixPencilLift
