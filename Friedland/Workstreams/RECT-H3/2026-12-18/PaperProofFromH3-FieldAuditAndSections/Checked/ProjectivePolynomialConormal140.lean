import ProjectiveNonfullContactSpan139

/-! Integration of true first-order conormal equations along a polynomial
Jacobian chart. Unlike the earlier affine one-factor arc, every factor
at every label may vary at once. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]

private theorem arc_line0_140 {U V : Type*} (A E : Matrix U V K) :
    pCoeff 0 (affineLine A E) = A := by
  ext i j
  simp [affineLine, pCoeff, smul_eq_mul]

private theorem arc_line1_140 {U V : Type*} (A E : Matrix U V K) :
    pCoeff 1 (affineLine A E) = E := by
  ext i j
  simp [affineLine, pCoeff, smul_eq_mul]

private theorem faithful_on_rank140 (A : Matrix I J K) (P : Matrix D I K)
    (Q : Matrix J D K) (hA : A.rank ≤ Fintype.card D) (hB : (P*A*Q).det ≠ 0) :
    LinearMap.ker (P*A).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hr : (P*A).rank = A.rank := by
    have hs : Fintype.card D ≤ (P*A).rank :=
      (rank_of_det_ne_zero hB).ge.trans (rank_mul_le_left _ _)
    exact (rank_mul_le_right P A).antisymm (hA.trans hs)
  exact (Submodule.eq_of_le_of_finrank_le
    (show LinearMap.ker A.mulVecLin ≤ LinearMap.ker (P*A).mulVecLin by
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp _ _)
    (by
      have hp := LinearMap.finrank_range_add_finrank_ker (P*A).mulVecLin
      have ha := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      change (P*A).rank + _ = _ at hp
      change A.rank + _ = _ at ha
      omega)).symm

theorem genuine_kernel_arc_of_polynomial140 (F : Matrix I J K[X])
    (f g : Matrix J Unit K)
    (hmax : ∀ t : K, (atParam F t).rank ≤ (atParam F 0).rank)
    (hf : (atParam F 0)*f = 0) (hg : pCoeff 1 F*f + (atParam F 0)*g = 0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 0 = 1 ∧
      pCoeff 0 N = f ∧ pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, d.eval t ≠ 0 → atParam F t * atParam N t = 0 := by
  classical
  obtain ⟨P,Q,hUnit⟩ := range_compression131 (atParam F 0)
  let U := affineLine f g
  let W := P.map C * F
  let B := W * Q.map C
  let d := B.det
  let Z := ((Q.map C)*B.adjugate) * (W*U)
  let N := d • U - Z
  have WF : ∀ t : K, atParam W t = P * (atParam F t) := by
    intro t
    simp [W,atParam_mul,atParam_const]
  have BF : ∀ t : K, atParam B t = P * (atParam F t) * Q := by
    intro t
    simp [B,atParam_mul,atParam_const,WF]
  have hd0 : d.eval 0 = 1 := by
    change B.det.eval 0 = 1
    rw [eval_det,BF]
    rw [hUnit,Matrix.det_one]
  have hW : W * Z = d • (W*U) := by
    calc
      W * Z = ((W * Q.map C) * B.adjugate) * (W*U) := by
        simp only [Z, Matrix.mul_assoc]
      _ = d • (W*U) := by
        change (B * B.adjugate) * (W*U) = _
        rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have hN : W*N=0 := by
    dsimp only [N]
    rw [Matrix.mul_sub, Matrix.mul_smul, hW, sub_self]
  have hF0 : pCoeff 0 (F*U) = 0 := by
    dsimp only [U]
    rw [pCoeff_mul_zero, coeff_zero_matrix132, arc_line0_140,hf]
  have hF1 : pCoeff 1 (F*U) = 0 := by
    dsimp only [U]
    rw [pCoeff_mul_one, arc_line1_140, coeff_zero_matrix132 F, arc_line0_140,hg]
  have hW0 : pCoeff 0 (W*U) = 0 := by
    dsimp only [W]
    rw [Matrix.mul_assoc, pCoeff_mul_zero,hF0,Matrix.mul_zero]
  have hW1 : pCoeff 1 (W*U) = 0 := by
    dsimp only [W]
    rw [Matrix.mul_assoc,pCoeff_mul_one,hF0,hF1, Matrix.mul_zero,Matrix.mul_zero,add_zero]
  have hZ0 : pCoeff 0 Z = 0 := by
    dsimp only [Z]
    rw [pCoeff_mul_zero,hW0, Matrix.mul_zero]
  have hZ1 : pCoeff 1 Z = 0 := by
    dsimp only [Z]
    rw [pCoeff_mul_one,hW0,hW1,Matrix.mul_zero,Matrix.mul_zero,add_zero]
  have hNd0 : pCoeff 0 (d • U) = f := by
    ext j u
    have hdc : d.coeff 0 = 1 := by simpa only [coeff_zero_eq_eval_zero] using hd0
    simp [pCoeff,U,affineLine,smul_eq_mul,Polynomial.coeff_mul,hdc]
  have hNd1 : pCoeff 1 (d • U) = d.coeff 1 • f + g := by
    ext j u
    have hdc : d.coeff 0 = 1 := by simpa only [coeff_zero_eq_eval_zero] using hd0
    have hstrip : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} := by decide
    simp [pCoeff,U,affineLine,smul_eq_mul,Polynomial.coeff_mul, hstrip,hdc, add_comm]
  refine ⟨N,d,hd0,?_,?_,fun t ht => ?_⟩
  · have hcoeff : pCoeff 0 N = pCoeff 0 (d • U) - pCoeff 0 Z := by
      ext j u
      simp [N,pCoeff]
    rw [hcoeff,hNd0,hZ0,sub_zero]
  · have hcoeff : pCoeff 1 N = pCoeff 1 (d • U) - pCoeff 1 Z := by
      ext j u
      simp [N,pCoeff]
    rw [hcoeff,hNd1,hZ1,sub_zero]
  have eB : (P*(atParam F t)*Q).det ≠ 0 := by simpa only [d,eval_det,BF] using ht
  have hj := faithful_on_rank140 (atParam F t) P Q (by simpa only [Fintype.card_fin] using hmax t) eB
  have HP : (P * (atParam F t)) * atParam N t = 0 := by
    have HP := congrArg (fun M => atParam M t) hN
    rw [atParam_mul,WF] at HP
    have hz : atParam (0 : Matrix (Fin (atParam F 0).rank) Unit K[X]) t = 0 := by
      ext i j
      change Polynomial.eval t (0 : K[X]) = 0
      exact Polynomial.eval_zero
    rwa [hz] at HP
  have hv : (atParam N t).col () ∈ LinearMap.ker (P*(atParam F t)).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    change ((P*(atParam F t)) * atParam N t).col () = 0
    rw [HP]
    rfl
  rw [hj,LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
  change ((atParam F t) * atParam N t).col () = 0 at hv
  ext i j
  cases j
  exact congrFun hv i


#print axioms genuine_kernel_arc_of_polynomial140
end
end RectangularH3.Projective
