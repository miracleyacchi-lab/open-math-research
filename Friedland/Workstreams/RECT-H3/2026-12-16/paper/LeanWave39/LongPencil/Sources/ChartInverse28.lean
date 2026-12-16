import PivotSection28

/-! Both the true kernel and the true range of a polynomial matrix
    admit polynomial presentations on one common principal open. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J]

theorem inverse_chart28 (M : Matrix I J (MvPolynomial σ ℂ)) :
    ∃ (D : MvPolynomial σ ℂ) (B : Matrix J I (MvPolynomial σ ℂ)),
      Contact.Generic (fun x =>
        let A := M.map (eval x)
        let L := B.map (eval x)
        eval x D ≠ 0 ∧ ∀ v : J → ℂ, A *ᵥ (L *ᵥ (A *ᵥ v)) = eval x D • (A *ᵥ v)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨z,hz⟩ := (max_rank28 M).nonempty
  obtain ⟨P,hP⟩ := compress28 (M.map (eval z))
  obtain ⟨Q,hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hP
  let P' := P.map (C : ℂ →+* MvPolynomial σ ℂ)
  let Q' := Q.map (C : ℂ →+* MvPolynomial σ ℂ)
  let W := P' * M * Q'
  have ep (x : σ → ℂ) : P'.map (eval x) = P := by ext; simp [P']
  have eq (x : σ → ℂ) : Q'.map (eval x) = Q := by ext; simp [Q']
  have ew (x : σ → ℂ) : W.map (eval x) = P * M.map (eval x) * Q := by
    unfold W
    rw [Matrix.map_mul,Matrix.map_mul,ep,eq]
  have ed (x : σ → ℂ) : eval x W.det = (P * M.map (eval x) * Q).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,ew]
  have hn : W.det ≠ 0 := by
    intro h
    have h1 := ed z
    rw [h,map_zero,hQ,Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨W.det,Q' * W.adjugate * P',W.det,hn,?_⟩
  intro x hx
  refine ⟨hx,?_⟩
  intro v
  let A := M.map (eval x)
  let T := P * A * Q
  have hd : eval x W.det = T.det := ed x
  have ht : Function.Surjective T.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd ▸ hx)))
  have hsur : Function.Surjective (P*A).mulVec := by
    intro y
    obtain ⟨w,hw⟩ := ht y
    exact ⟨Q *ᵥ w,(Matrix.mulVec_mulVec _ _ _).trans hw⟩
  have hker := compressed_kernel28 A P (hz x) hsur
  have eb : (Q' * W.adjugate * P').map (eval x) = Q * T.adjugate * P := by
    rw [Matrix.map_mul,Matrix.map_mul,ep,eq,← RingHom.mapMatrix_apply,
      RingHom.map_adjugate,RingHom.mapMatrix_apply,ew]
  have hv : ((Q*T.adjugate*P) *ᵥ (A *ᵥ v)) - T.det • v ∈ LinearMap.ker (P*A).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change (P*A) *ᵥ _ = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    change ((T*T.adjugate)*P) *ᵥ (A *ᵥ v) - T.det • ((P*A) *ᵥ v) = 0
    rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec,sub_self]
  rw [hker,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero] at hv
  rw [eb,hd]
  exact hv

theorem polynomial_charts28 [DecidableEq I] [DecidableEq J]
    (M : Matrix I J (MvPolynomial σ ℂ)) :
    ∃ (K : Matrix J J (MvPolynomial σ ℂ)) (F : Matrix I I (MvPolynomial σ ℂ)),
      Contact.Generic (fun x =>
        LinearMap.range (K.map (eval x)).mulVecLin = LinearMap.ker (M.map (eval x)).mulVecLin ∧
        LinearMap.ker (F.map (eval x)).mulVecLin = LinearMap.range (M.map (eval x)).mulVecLin) := by
  obtain ⟨D,B,h⟩ := inverse_chart28 M
  refine ⟨D • 1 - B*M,D • 1 - M*B,h.mono ?_⟩
  rintro x ⟨hd,hh⟩
  let A := M.map (eval x)
  let L := B.map (eval x)
  let d := eval x D
  have hJ : (D • (1 : Matrix J J (MvPolynomial σ ℂ))).map (eval x) = d • 1 := by
    ext i j
    by_cases hi : i = j <;> simp [Matrix.smul_apply,hi,d]
  have hI : (D • (1 : Matrix I I (MvPolynomial σ ℂ))).map (eval x) = d • 1 := by
    ext i j
    by_cases hi : i = j <;> simp [Matrix.smul_apply,hi,d]
  have msubJ : (D • 1 - B*M).map (eval x) =
      (D • (1 : Matrix J J (MvPolynomial σ ℂ))).map (eval x) - (B*M).map (eval x) := by ext; simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
  have msubI : (D • 1 - M*B).map (eval x) =
      (D • (1 : Matrix I I (MvPolynomial σ ℂ))).map (eval x) - (M*B).map (eval x) := by ext; simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
  rw [msubJ,msubI,hJ,hI,Matrix.map_mul,Matrix.map_mul]
  change LinearMap.range (d • 1 - L*A).mulVecLin = LinearMap.ker A.mulVecLin ∧
    LinearMap.ker (d • 1 - A*L).mulVecLin = LinearMap.range A.mulVecLin
  constructor
  · ext v
    constructor
    · rintro ⟨w,rfl⟩
      apply LinearMap.mem_ker.mpr
      change A *ᵥ ((d • 1 - L*A) *ᵥ w) = 0
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,
        Matrix.mulVec_sub,Matrix.mulVec_smul,sub_eq_zero]
      exact (hh w).symm
    · intro hv
      refine ⟨d⁻¹ • v,?_⟩
      change (d • 1 - L*A) *ᵥ (d⁻¹ • v) = v
      rw [Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec,show A *ᵥ v = 0 from LinearMap.mem_ker.mp hv,
        Matrix.mulVec_zero,sub_zero,inv_smul_smul₀ hd]
  · ext y
    rw [LinearMap.mem_ker]
    change (d • 1 - A*L) *ᵥ y = 0 ↔ _
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,sub_eq_zero]
    constructor
    · intro hy
      refine ⟨d⁻¹ • (L *ᵥ y),?_⟩
      change A *ᵥ (d⁻¹ • (L *ᵥ y)) = y
      rw [Matrix.mulVec_smul,← hy,inv_smul_smul₀ hd]
    · rintro ⟨v,rfl⟩
      exact (hh v).symm

#print axioms inverse_chart28
#print axioms polynomial_charts28
end
end RectangularH3.FortyEight
