import CoreFanMotionLift286

/-! Literal fixed-pair Gale arc via a fixed maximal-rank pivot. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq D]

def affineLine {I J : Type*} (A E : Matrix I J K) : Matrix I J K[X] :=
  A.map C + (X : K[X]) • E.map C

private theorem coeff_line_zero {I J : Type*} (A E : Matrix I J K) :
    pCoeff 0 (affineLine A E) = A := by
  ext i j
  simp [affineLine, pCoeff, smul_eq_mul]

private theorem coeff_line_one {I J : Type*} (A E : Matrix I J K) :
    pCoeff 1 (affineLine A E) = E := by
  ext i j
  simp [affineLine, pCoeff, smul_eq_mul]

theorem atParam_line' {I J : Type*} (A E : Matrix I J K) (t : K) :
    atParam (affineLine A E) t = A + t • E := by
  ext i j
  simp [affineLine, atParam, smul_eq_mul]
  exact mul_comm _ _

private theorem faithful_on_rank (A : Matrix I J K) (P : Matrix D I K)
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

/-- Given an actual maximal-rank Gale operator and a first-order solution,
produce the numerator of one genuine kernel arc. The position and derivative
are specified before the arc is constructed, and all exact kernel equations
hold away from its one compressed pivot. -/
theorem genuine_kernel_arc_of_compression (A E : Matrix I J K)
    (P : Matrix D I K) (Q : Matrix J D K) (f g : Matrix J Unit K)
    (ok : K → Prop) (hUnit : P*A*Q = 1)
    (hmax : ∀ t : K, ok t → (A+t • E).rank ≤ Fintype.card D)
    (hf : A*f = 0) (hg : E*f + A*g = 0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 0 = 1 ∧
      pCoeff 0 N = f ∧ pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, ok t → d.eval t ≠ 0 → (A+t • E) * ((d.eval t)⁻¹ • atParam N t) = 0 := by
  classical
  let F := affineLine A E
  let U := affineLine f g
  let W := P.map C * F
  let B := W * Q.map C
  let d := B.det
  let Z := ((Q.map C)*B.adjugate) * (W*U)
  let N := d • U - Z
  have WF : ∀ t : K, atParam W t = P * (A+t • E) := by
    intro t
    simp [W,F,atParam_mul,atParam_const,atParam_line']
  have BF : ∀ t : K, atParam B t = P * (A+t • E) * Q := by
    intro t
    simp [B,atParam_mul,atParam_const,WF]
  have hd0 : d.eval 0 = 1 := by
    change B.det.eval 0 = 1
    rw [eval_det,BF]
    simp [hUnit]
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
    dsimp only [F,U]
    rw [pCoeff_mul_zero, coeff_line_zero, coeff_line_zero,hf]
  have hF1 : pCoeff 1 (F*U) = 0 := by
    dsimp only [F,U]
    rw [pCoeff_mul_one, coeff_line_one, coeff_line_one,
      coeff_line_zero, coeff_line_zero,hg]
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
  refine ⟨N,d,hd0,?_,?_,fun t hok ht => ?_⟩
  · have hcoeff : pCoeff 0 N = pCoeff 0 (d • U) - pCoeff 0 Z := by
      ext j u
      simp [N,pCoeff]
    rw [hcoeff,hNd0,hZ0,sub_zero]
  · have hcoeff : pCoeff 1 N = pCoeff 1 (d • U) - pCoeff 1 Z := by
      ext j u
      simp [N,pCoeff]
    rw [hcoeff,hNd1,hZ1,sub_zero]
  rw [Matrix.mul_smul]
  suffices H : (A+t • E) * atParam N t = 0 by rw [H,smul_zero]
  have eB : (P*(A+t • E)*Q).det ≠ 0 := by simpa only [d,eval_det,BF] using ht
  have hj := faithful_on_rank (A+t • E) P Q (hmax t hok) eB
  have HP : (P * (A+t • E)) * atParam N t = 0 := by
    have HP := congrArg (fun M => atParam M t) hN
    rw [atParam_mul,WF] at HP
    simpa [atParam] using HP
  have hv : (atParam N t).col () ∈ LinearMap.ker (P*(A+t • E)).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    change ((P*(A+t • E)) * atParam N t).col () = 0
    rw [HP]
    rfl
  rw [hj,LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
  change ((A+t • E) * atParam N t).col () = 0 at hv
  ext i j
  cases j
  exact congrFun hv i

#print axioms genuine_kernel_arc_of_compression
end
end RectangularH3.Projective.MotionLift

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- A base ambient pivot supplies precisely one more regularity guard. -/
theorem rank_lower_on_pivot291 (A E : Matrix I J K) :
    ∃ e : K[X], e.eval 0 ≠ 0 ∧ ∀ t : K, e.eval t≠0 → A.rank ≤ (A+t • E).rank := by
  classical
  obtain ⟨P,Q,hOne⟩ := range_compression131 A
  let T := P.map C * affineLine A E * Q.map C
  let d := T.det
  have hdet (t : K) : d.eval t=(P*(A+t • E)*Q).det := by
    rw [show d=T.det by rfl,eval_det]
    simp [T,atParam_mul,atParam_const,atParam_line']
  refine ⟨d,by simp [hdet, hOne],fun t ht => ?_⟩
  rw [hdet] at ht
  have hc := rank_of_det_ne_zero ht
  rw [Fintype.card_fin] at hc
  exact hc.ge.trans <| (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end
end RectangularH3.Projective.MotionLift

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem genuine_kernel_arc_of_maximal_line (A E : Matrix I J K) (f g : Matrix J Unit K)
    (ok : K → Prop) (hmax : ∀ t : K, ok t → (A+t • E).rank ≤ A.rank)
    (hf : A*f=0) (hg : E*f + A*g=0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 0 = 1 ∧
      pCoeff 0 N = f ∧ pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, ok t → d.eval t ≠ 0 → (A+t • E) * ((d.eval t)⁻¹ • atParam N t) = 0 := by
  obtain ⟨P,Q,hPQ⟩ := range_compression131 A
  exact genuine_kernel_arc_of_compression A E P Q f g ok hPQ
    (fun t ht => by simpa only [Fintype.card_fin] using hmax t ht) hf hg

variable {H R V : Type*} {C : R → Type*}

/-- Entries of the map from the direct sum of the pair annihilators to the
rows of Gale equations. The column index stays attached to its pair label. -/
def fixedPairGale (B : (i : R) → C i → V → K) (Γ : Matrix H R K) :
    Matrix (H × V) ((i : R) × C i) K :=
  Matrix.of fun hv j => Γ hv.1 j.1 * B j.1 j.2 hv.2

theorem fixedPairGale_line (B : (i : R) → C i → V → K) (Γ Δ : Matrix H R K) (t : K) :
    fixedPairGale B (Γ+t • Δ) = fixedPairGale B Γ + t • fixedPairGale B Δ := by
  ext i j
  simp [fixedPairGale, smul_eq_mul, add_mul, mul_assoc]

variable [Fintype R] [∀ i, Fintype (C i)]

/-- Each readout is the Gale coefficient sum of literal frame expansions,
not a free column associated to the same label. -/
theorem fixedPairGale_row (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K) (h : H) (v : V) :
    (fixedPairGale B Γ * f) (h,v) () =
      ∑ i, Γ h i * (∑ j, B i j v * f ⟨i,j⟩ ()) := by
  classical
  simp only [Matrix.mul_apply, fixedPairGale, Matrix.of_apply, Fintype.sum_sigma,
    Finset.mul_sum, mul_assoc]


variable [Fintype H] [Fintype V]

/-- For every admissible first-order velocity on one fixed pair configuration,
there is an exact arc of conormals of full-row-rank Gale matrices. It is that
arc, not one drawn from a second pair configuration, which carries the
prescribed value and first derivative. -/
theorem actual_fixed_pair_gale_arc (B : (i : R) → C i → V → K) (Γ Δ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ t : K, (Γ+t • Δ).rank = Fintype.card H →
      (fixedPairGale B (Γ+t • Δ)).rank ≤ (fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : fixedPairGale B Δ * f + fixedPairGale B Γ * g = 0) :
    ∃ (N : Matrix ((i : R) × C i) Unit K[X]) (d q : K[X]),
      d.eval 0 = 1 ∧ q.eval 0 ≠ 0 ∧ pCoeff 0 N = f ∧
      pCoeff 1 N = d.coeff 1 • f + g ∧
      ∀ t : K, q.eval t ≠ 0 → d.eval t ≠ 0 ∧ (Γ+t • Δ).rank = Fintype.card H ∧
        fixedPairGale B (Γ+t • Δ) * ((d.eval t)⁻¹ • atParam N t) = 0 := by
  classical
  obtain ⟨N,d,hd,h0,h1,hker⟩ := genuine_kernel_arc_of_maximal_line
    (fixedPairGale B Γ) (fixedPairGale B Δ) f g
    (fun t => (Γ+t • Δ).rank = Fintype.card H)
    (fun t ht => by rw [← fixedPairGale_line]; exact hmax t ht) hf hg
  obtain ⟨e,he,hlo⟩ := rank_lower_on_pivot291 Γ Δ
  refine ⟨N,d,d*e,hd,by simp [hd,he],h0,h1,fun t ht => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  have hr := hlo t ht.2
  rw [hΓ] at hr
  have hfull := (rank_le_card_height _).antisymm hr
  exact ⟨ht.1,hfull,by
    rw [fixedPairGale_line]
    exact hker t hfull ht.1⟩

#print axioms genuine_kernel_arc_of_maximal_line
#print axioms actual_fixed_pair_gale_arc
#print axioms fixedPairGale_row
end
end RectangularH3.Projective.MotionLift
