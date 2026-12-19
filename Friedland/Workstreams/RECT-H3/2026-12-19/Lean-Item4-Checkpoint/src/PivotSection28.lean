import LinkedProjection28

/-! Given a selected point of maximal rank, any prescribed kernel vector
    there extends to a polynomial section of the moving kernel. No
    constant-rank or smoothness assumption away from that point. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J]

theorem compress28 (A : Matrix I J ℂ) :
    ∃ P : Matrix (Fin (Gale.rankC A)) I ℂ, Function.Surjective (P*A).mulVec := by
  classical
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[ℂ] (Fin (Gale.rankC A) → ℂ) := (Module.finBasis ℂ S).equivFun
  obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := LinearMap.toMatrix' (e.toLinearMap.comp q)
  have hP : P.mulVecLin = e.toLinearMap.comp q := Matrix.toLin'_toMatrix' _
  refine ⟨P,?_⟩
  intro t
  let a : S := e.symm t
  obtain ⟨u,hu⟩ : ∃ u, A.mulVecLin u = a.val := a.property
  refine ⟨u,?_⟩
  rw [← Matrix.mulVec_mulVec]
  change P.mulVecLin (A.mulVecLin u) = t
  rw [hP,hu,LinearMap.comp_apply]
  have hleft : q a.val = a := congrFun (congrArg DFunLike.coe hq) a
  rw [hleft]
  exact e.apply_symm_apply _

theorem compressed_kernel28 {d : ℕ} (A : Matrix I J ℂ) (P : Matrix (Fin d) I ℂ)
    (hd : Gale.rankC A ≤ d) (hs : Function.Surjective (P*A).mulVec) :
    LinearMap.ker (P*A).mulVecLin = LinearMap.ker A.mulVecLin := by
  classical
  have he : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (P*A).mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    change (P*A) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec,show A *ᵥ v = 0 from LinearMap.mem_ker.mp hv,Matrix.mulVec_zero]
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le he
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  have h' := (P*A).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin] at h'
  unfold Gale.rankC at hd
  omega

omit [Fintype I] in
theorem map_vector28 {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T)
    (M : Matrix I J R) (v : J → R) :
    g ∘ (M *ᵥ v) = M.map g *ᵥ (g ∘ v) := funext (g.map_mulVec M v)

theorem onto_section28 (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (hs : Function.Surjective (M.map (eval z)).mulVec)
    (v : J → ℂ) (hv : (M.map (eval z)).mulVec v = 0) :
    ∃ u : J → MvPolynomial σ ℂ, eval z ∘ u = v ∧
      ∀ x, (M.map (eval x)).mulVec (eval x ∘ u) = 0 := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  let W := B.map (C : ℂ →+* MvPolynomial σ ℂ)
  let X := M * W
  let w := (C : ℂ →+* MvPolynomial σ ℂ) ∘ v
  let u := X.det • w - W *ᵥ (X.adjugate *ᵥ (M *ᵥ w))
  have hw : eval z ∘ w = v := by funext i; simp [w]
  have hd : eval z X.det = 1 := by
    have hW : W.map (eval z) = B := by ext; simp [W]
    unfold X
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hW,hB,Matrix.det_one]
  have hk : M *ᵥ u = 0 := by
    unfold u
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    change X.det • (M *ᵥ w) - (X * X.adjugate) *ᵥ (M *ᵥ w) = 0
    rw [Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]
  refine ⟨u,?_,?_⟩
  · have h0 : eval z ∘ (W *ᵥ (X.adjugate *ᵥ (M *ᵥ w))) = 0 := by
      rw [map_vector28,map_vector28,map_vector28,hw,hv,Matrix.mulVec_zero,Matrix.mulVec_zero]
    funext i
    change eval z (X.det * w i - _) = v i
    rw [map_sub,map_mul,hd,one_mul]
    exact (congrArg₂ (· - ·) (congrFun hw i) (congrFun h0 i)).trans (sub_zero _)
  · intro x
    rw [← map_vector28,hk]
    funext i
    exact map_zero _

#print axioms compress28
#print axioms compressed_kernel28
#print axioms onto_section28
end
end RectangularH3.FortyEight
