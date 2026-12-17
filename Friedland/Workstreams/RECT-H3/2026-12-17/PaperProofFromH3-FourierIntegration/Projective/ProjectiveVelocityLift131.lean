import ProjectiveThirdQuotient130
import Mathlib.Algebra.Polynomial.Roots

/-! HIGHER §1: at the same maximal-rank base point, every coefficient-line
direction has a lift into the genuine right-kernel tangent equations.
This next step does not postulate any support-velocity directions. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]

/-- Explicit range compression at the base point. This is the same
rank-factorization used internally by the checked fixed-pair arc theorem. -/
theorem range_compression131 (A : Matrix I J K) :
    ∃ (P : Matrix (Fin A.rank) I K) (Q : Matrix J (Fin A.rank) K), P * A * Q = 1 := by
  classical
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[K] (Fin A.rank → K) := (Module.finBasis K S).equivFun
  obtain ⟨l, hl⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨r, hr⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    A.mulVecLin.range_rangeRestrict
  let P := LinearMap.toMatrix' (e.toLinearMap.comp l)
  let Q := LinearMap.toMatrix' (r.comp e.symm.toLinearMap)
  refine ⟨P, Q, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one]
  change (Matrix.toLin' P).comp ((Matrix.toLin' A).comp (Matrix.toLin' Q)) = _
  unfold P Q
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have hright : A.mulVecLin.rangeRestrict (r (e.symm x)) = e.symm x :=
    DFunLike.congr_fun hr (e.symm x)
  have hleft : l (S.subtype (e.symm x)) = e.symm x := DFunLike.congr_fun hl (e.symm x)
  have hh : A.mulVecLin (r (e.symm x)) = S.subtype (e.symm x) :=
    congrArg (fun y : S => (y : I → K)) hright
  rw [hh, hleft, e.apply_symm_apply]

private theorem full_range_compression131 [DecidableEq D] (A : Matrix I J K) (P : Matrix D I K)
    (Q : Matrix J D K) (hmax : A.rank ≤ Fintype.card D) (hdet : (P*(A*Q)).det ≠ 0) :
    LinearMap.range (A*Q).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact ⟨Q.mulVecLin v,by rw [Matrix.mulVecLin_mul,LinearMap.comp_apply]⟩
  · exact hmax.trans <| (rank_of_det_ne_zero hdet).ge.trans (rank_mul_le_right _ _)

private theorem vanish_on_poly_open131 [Infinite K] (p q : K[X]) (hq : q ≠ 0)
    (h : ∀ t : K, q.eval t ≠ 0 → p.eval t = 0) : p = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right hq
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_zero]
  by_cases hz : q.eval t = 0
  · rw [hz,mul_zero]
  · rw [h t hz,zero_mul]

omit [Fintype I] in
private theorem column_product131 {L : Type*} [Fintype L]
    (M : Matrix I L K) (u : Matrix L Unit K) :
    (M*u).col () = M.mulVecLin (u.col ()) := rfl

/-- Suppose the physical pair is fixed and the base Gale operator has
maximal rank on a nonempty open of a coefficient line through the base.
Then the first-order inhomogeneity along that line is in its *base* range.
The proof specializes one adjugate identity as a polynomial, not a limit
through separately chosen pivots. -/
theorem velocity_lift_of_compression131 [Infinite K] [DecidableEq D]
    (A E : Matrix I J K) (P : Matrix D I K) (Q : Matrix J D K)
    (f : Matrix J Unit K) (q : K[X]) (hq : q ≠ 0)
    (hunit : P*(A*Q) = 1)
    (hmax : ∀ t : K, q.eval t ≠ 0 → (A+t • E).rank ≤ Fintype.card D)
    (hf : A*f=0) :
    ∃ g : Matrix J Unit K, E*f + A*g = 0 := by
  classical
  let F := affineLine A E
  let C₁ := F * Q.map C
  let B := P.map C * C₁
  let d := B.det
  let e := E*f
  let N := d • e.map C - C₁ * (B.adjugate * (P.map C * e.map C))
  have Ceval (t : K) : atParam C₁ t = (A+t • E)*Q := by
    simp [C₁,F,atParam_mul,atParam_const,atParam_line']
  have Beval (t : K) : atParam B t = P*((A+t • E)*Q) := by
    simp [B,atParam_mul,atParam_const,Ceval]
  have d0 : d.eval 0 = 1 := by
    change B.det.eval 0 = 1
    rw [eval_det,Beval]
    simp [hunit]
  have Neval (t : K) :
      atParam N t = (d.eval t) • e -
        ((A+t • E)*Q) * ((P*((A+t • E)*Q)).adjugate * (P*e)) := by
    have he₁ : atParam (d • e.map C) t = (d.eval t) • e := by
      ext i j
      change (d * C (e i j)).eval t = d.eval t * e i j
      simp
    have he₂ (U W : Matrix I Unit K[X]) :
        atParam (U-W) t = atParam U t - atParam W t := by
      ext i j
      change ((U-W) i j).eval t = (U i j).eval t - (W i j).eval t
      exact map_sub (evalRingHom t) (U i j) (W i j)
    dsimp only [N]
    rw [he₂,he₁,atParam_mul,Ceval,atParam_mul,atParam_adj,Beval,
      atParam_mul,atParam_const,atParam_const]
  have hN (t : K) (ht : t ≠ 0) (hqt : q.eval t ≠ 0) (hdt : d.eval t ≠ 0) :
      atParam N t = 0 := by
    let M := A+t • E
    let J₁ := M*Q
    let B₁ := P*J₁
    have hB : B₁.det = d.eval t := by
      change B₁.det = B.det.eval t
      simp only [eval_det,Beval,B₁,J₁,M]
    have hr := full_range_compression131 M P Q (hmax t hqt) (by rwa [hB])
    have he : e = M*(t⁻¹ • f) := by
      rw [Matrix.mul_smul]
      dsimp only [M,e]
      rw [Matrix.add_mul,hf,zero_add,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ ht,one_smul]
    have hem : e.col () ∈ LinearMap.range J₁.mulVecLin := by
      rw [hr]
      refine ⟨(t⁻¹ • f).col (),?_⟩
      rw [← column_product131,← he]
    obtain ⟨v,hv⟩ := hem
    let v₁ : Matrix D Unit K := Matrix.of fun i _ => v i
    have hve : J₁*v₁ = e := by
      ext i j
      cases j
      exact congrFun hv i
    rw [Neval]
    change d.eval t • e - J₁*(B₁.adjugate*(P*e)) = 0
    rw [← hve,← Matrix.mul_assoc P J₁]
    change d.eval t • (J₁*v₁) - J₁*(B₁.adjugate*(B₁*v₁)) = 0
    rw [← Matrix.mul_assoc B₁.adjugate B₁,Matrix.adjugate_mul,hB,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,sub_self]
  have d_ne : d ≠ 0 := fun dh => by simp [dh] at d0
  have hzero : N = 0 := by
    apply Matrix.ext
    intro i j
    change N i j = 0
    apply vanish_on_poly_open131 (N i j) (X*(q*d))
      (mul_ne_zero X_ne_zero (mul_ne_zero hq d_ne))
    intro t h
    simp only [Polynomial.eval_mul,Polynomial.eval_X,mul_ne_zero_iff] at h
    exact congrFun (congrFun (hN t h.1 h.2.1 h.2.2) i) j
  have hbase := Neval 0
  have hz : atParam (0 : Matrix I Unit K[X]) 0 = 0 := by simp [atParam]
  rw [hzero,hz,d0,one_smul,zero_smul,add_zero,hunit,Matrix.adjugate_one,
    Matrix.one_mul,Matrix.mul_assoc] at hbase
  refine ⟨-(Q*(P*e)),?_⟩
  rw [Matrix.mul_neg,← sub_eq_add_neg]
  exact hbase.symm

/-- All base kernel words lift along any allowed coefficient line, without
a premise asserting that a compatible word velocity already exists. -/
theorem velocity_lift_of_maximal_line131 [Infinite K]
    (A E : Matrix I J K) (f : Matrix J Unit K) (q : K[X]) (hq : q ≠ 0)
    (hmax : ∀ t : K, q.eval t ≠ 0 → (A+t • E).rank ≤ A.rank)
    (hf : A*f=0) :
    ∃ g : Matrix J Unit K, E*f + A*g = 0 := by
  obtain ⟨P,Q,hUnit⟩ := range_compression131 A
  exact velocity_lift_of_compression131 A E P Q f q hq
    (by rwa [← Matrix.mul_assoc])
    (fun t h => by simpa only [Fintype.card_fin] using hmax t h) hf

#print axioms range_compression131
#print axioms velocity_lift_of_compression131
#print axioms velocity_lift_of_maximal_line131
end
end RectangularH3.Projective
