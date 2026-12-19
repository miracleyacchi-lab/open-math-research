import CoreFanLiteralRankOpen294
import ContactColumns
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
variable {K R I J : Type*} [Field K] [Fintype R] [Fintype I] [DecidableEq I]

def fanGramPivot298 (B : Matrix R I K) (C : Matrix R J K) : Matrix I J K :=
  -(Bᵀ * B)⁻¹ * (Bᵀ * C)

omit [Fintype I] [DecidableEq I] in
theorem fan_gram_cross_relabel298 (π : Equiv.Perm R)
    (B : Matrix R I K) (C : Matrix R J K) :
    (B.submatrix π _root_.id)ᵀ * C.submatrix π _root_.id = Bᵀ * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp π (fun r => B r i * C r j)

theorem fan_gram_pivot_relabel298 (π : Equiv.Perm R)
    (B : Matrix R I K) (C : Matrix R J K) :
    fanGramPivot298 (B.submatrix π _root_.id) (C.submatrix π _root_.id) = fanGramPivot298 B C := by
  rw [fanGramPivot298, fan_gram_cross_relabel298, fan_gram_cross_relabel298, fanGramPivot298]

theorem fan_gram_mulVec_injective298 (B : Matrix R I K)
    (hG : IsUnit (Bᵀ * B).det) : Function.Injective B.mulVec := by
  intro x y h
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hG)
  simpa only [← Matrix.mulVec_mulVec] using congrArg Bᵀ.mulVec h

theorem fan_gram_split_factor298 [Fintype J] (H : Matrix R (I ⊕ J) K)
    (hRank : H.rank ≤ Fintype.card I)
    (hGram : IsUnit (((H.submatrix _root_.id Sum.inl)ᵀ * (H.submatrix _root_.id Sum.inl)).det)) :
    ∃ W : Matrix I J K, H.submatrix _root_.id Sum.inl * W = H.submatrix _root_.id Sum.inr := by
  classical
  let B := H.submatrix _root_.id Sum.inl
  let C := H.submatrix _root_.id Sum.inr
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range H.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩
  have hF : finrank K (LinearMap.range B.mulVecLin) = Fintype.card I := by
    rw [LinearMap.finrank_range_of_inj (fan_gram_mulVec_injective298 B hGram), Module.finrank_pi]
  have hR : LinearMap.range B.mulVecLin = LinearMap.range H.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rwa [hF, ← Matrix.rank]
  have HC (j : J) : ∃ v, B *ᵥ v = C.col j := by
    have hx : C.col j ∈ LinearMap.range H.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨Sum.inr j,rfl⟩
    rw [← hR] at hx
    exact hx
  choose v hv using HC
  refine ⟨Matrix.of (fun i j => v j i), ?_⟩
  change B * Matrix.of (fun i j => v j i) = C
  ext r j
  exact congrFun (hv j) r

theorem fan_gram_pivot_solves298 [Fintype J] (B : Matrix R I K) (C : Matrix R J K)
    (hG : IsUnit (Bᵀ * B).det) (hC : ∃ W : Matrix I J K, B * W = C)
    (v : I → K) (u : J → K) :
    B *ᵥ v + C *ᵥ u = 0 ↔ v = fanGramPivot298 B C *ᵥ u := by
  obtain ⟨W,rfl⟩ := hC
  have H : fanGramPivot298 B (B * W) = -W := by
    rw [fanGramPivot298, Matrix.neg_mul, ← Matrix.mul_assoc Bᵀ B W,
      Matrix.nonsing_inv_mul_cancel_left _ _ hG]
  rw [H, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  constructor
  · intro h
    have he : v+(W *ᵥ u) = 0 := fan_gram_mulVec_injective298 B hG (by simpa using h)
    exact eq_neg_of_add_eq_zero_left he
  · rintro rfl
    rw [neg_add_cancel, Matrix.mulVec_zero]

theorem fan_generic_has_real_point298 {σ : Type*} {P : (σ → ℂ) → Prop}
    (h : RectangularH3.Contact.Generic P) : ∃ y : σ → ℝ, P (fun i => (y i : ℂ)) := by
  obtain ⟨D,hD,hP⟩ := h
  by_contra h
  apply hD
  let s : σ → Set ℂ := fun _ => Set.range (fun r : ℝ => (r : ℂ))
  apply MvPolynomial.funext_set s (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  rw [map_zero]
  by_contra hn
  have hi : ∀ i, ∃ r : ℝ, (r : ℂ) = x i := fun i => hx i (Set.mem_univ _)
  choose y hy using hi
  exact h ⟨y, (funext hy).symm ▸ hP x hn⟩

theorem fan_gram_real_seed298 (B : Matrix R I ℝ) (hB : Function.Injective B.mulVec) :
    IsUnit (Bᵀ * B).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hz : (Bᵀ * B) *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have hxy : (B *ᵥ (x-y)) ⬝ᵥ (B *ᵥ (x-y)) = 0 := by
    have H := Matrix.dotProduct_transpose_mulVec B (x-y) (B *ᵥ (x-y))
    rwa [Matrix.mulVec_mulVec,hz,dotProduct_zero,eq_comm] at H
  have hx : x-y=0 := hB (by simpa using dotProduct_self_eq_zero.mp hxy)
  exact sub_eq_zero.mp hx

theorem fan_gram_poly_open298 {σ : Type*} (B : Matrix R I (MvPolynomial σ ℂ))
    (hReal : ∀ y : σ → ℝ, ∃ A : Matrix R I ℝ,
      B.map (MvPolynomial.eval (fun i => (y i : ℂ))) = A.map Complex.ofRealHom)
    (hSeed : ∃ y : σ → ℂ, Function.Injective (B.map (MvPolynomial.eval y)).mulVec) :
    RectangularH3.Contact.Generic fun x : σ → ℂ =>
      IsUnit (((B.map (MvPolynomial.eval x))ᵀ * B.map (MvPolynomial.eval x)).det) := by
  obtain ⟨y,hy⟩ := fan_generic_has_real_point298
    (RectangularH3.Contact.generic_injective B hSeed)
  obtain ⟨A,hA⟩ := hReal y
  rw [hA] at hy
  have hAi : Function.Injective A.mulVec := by
    intro u v huv
    have h : A.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ u) =
        A.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v) := by
      funext r
      simpa only [RingHom.map_mulVec] using congrArg Complex.ofRealHom (congrFun huv r)
    have H := hy h
    exact funext fun i => Complex.ofReal_injective (congrFun H i)
  have hG := (fan_gram_real_seed298 A hAi).map Complex.ofRealHom
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map] at hG
  let D := (Bᵀ * B).det
  have he (x : σ → ℂ) : MvPolynomial.eval x D =
      ((B.map (MvPolynomial.eval x))ᵀ * B.map (MvPolynomial.eval x)).det := by
    rw [show D = _ from rfl, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
      Matrix.transpose_map]
  have hD : MvPolynomial.eval (fun i => (y i : ℂ)) D ≠ 0 := by
    rw [he,hA]
    exact hG.ne_zero
  refine ⟨D, fun h => hD (by rw [h,map_zero]), fun x hx => ?_⟩
  exact isUnit_iff_ne_zero.mpr (he x ▸ hx)

def fanLiteralJacReal298 {a b c r : ℕ} (u : Arm293 a b c r → ℝ) :
    Matrix (Arm293 a b c r) (Fiber293 a b c) ℝ :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then u (p.1,.inr (.inl q.1.2)) * u (p.1,.inr (.inr q.2)) else 0
    | .inr (.inl j) => if j=q.1.2 then u (p.1,.inl q.1.1) * u (p.1,.inr (.inr q.2)) else 0
    | .inr (.inr k) => if k=q.2 then u (p.1,.inl q.1.1) * u (p.1,.inr (.inl q.1.2)) else 0

theorem fan_literal_poly_real298 {a b c r : ℕ} (u : Arm293 a b c r → ℝ) :
    (literalJacPoly294 a b c r).map (MvPolynomial.eval (fun p => (u p : ℂ))) =
      (fanLiteralJacReal298 u).map Complex.ofRealHom := by
  ext ⟨t,p⟩ q
  rcases p with p | (p | p) <;>
    simp only [Matrix.map_apply, literalJacPoly294, fanLiteralJacReal298, Matrix.of_apply] <;>
    split_ifs <;> simp

#print axioms fan_gram_pivot_relabel298
#print axioms fan_gram_split_factor298
#print axioms fan_gram_pivot_solves298
#print axioms fan_generic_has_real_point298
#print axioms fan_gram_poly_open298
#print axioms fan_literal_poly_real298
end
end RectangularH3.FortyEight.SmallWide
