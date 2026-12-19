import CoreFanRecordJacobian286

/-! A single polynomial fixed-pivot kernel projector, with prescribed
compatible jets in all source directions at once. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {σ I A O : Type*} [Fintype I] [Fintype A]
  [DecidableEq I] [DecidableEq A]

abbrev MultiP290 (σ : Type*) := MvPolynomial σ ℂ

def multiZero290 {m n : Type*} (B : Matrix m n (MultiP290 σ)) : Matrix m n ℂ :=
  B.map (eval 0)

def multiJet290 {m n : Type*} (a : σ) (B : Matrix m n (MultiP290 σ)) : Matrix m n ℂ :=
  B.map fun f => eval 0 (pderiv a f)

omit [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem multiJet_mul290 {m n p : Type*} [Fintype n] (a : σ)
    (B : Matrix m n (MultiP290 σ)) (D : Matrix n p (MultiP290 σ)) :
    multiJet290 a (B * D) = multiJet290 a B * multiZero290 D +
      multiZero290 B * multiJet290 a D := by
  ext i j
  simp only [multiJet290,multiZero290,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,
    map_sum,pderiv_mul,map_add,map_mul,Finset.sum_add_distrib]

def multiProjector290 (B : Matrix I A (MultiP290 σ)) (J : Matrix A I ℂ) :
    Matrix I I (MultiP290 σ) :=
  let S := J.map C * B
  S.det • 1 - B * S.adjugate * J.map C

theorem multiProjector_mul290 (B : Matrix I A (MultiP290 σ)) (J : Matrix A I ℂ) :
    multiProjector290 B J * B = 0 := by
  unfold multiProjector290
  dsimp only
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,sub_self]

theorem multiProjector_zero290 (B : Matrix I A (MultiP290 σ)) (J : Matrix A I ℂ)
    (hJ : J * multiZero290 B = 1) :
    multiZero290 (multiProjector290 B J) = 1 - multiZero290 B * J := by
  let f : MultiP290 σ →+* ℂ := eval 0
  let S := J.map C * B
  change (S.det • (1 : Matrix I I (MultiP290 σ)) - B * S.adjugate * J.map C).map f =
    1-B.map f*J
  have hc : (J.map C).map f = J := by ext i j; simp [f]
  have hs : S.map f = 1 := by
    rw [show S = _ from rfl,Matrix.map_mul,hc]
    exact hJ
  have hd : f S.det = 1 := by rw [f.map_det, RingHom.mapMatrix_apply, hs, Matrix.det_one]
  have hAdj : S.adjugate.map f = 1 := by
    change f.mapMatrix S.adjugate = 1
    rw [f.map_adjugate,RingHom.mapMatrix_apply,hs,Matrix.adjugate_one]
  rw [Matrix.map_sub f f.map_sub, Matrix.map_smul' f _ _ f.map_mul, Matrix.map_one,
    hd,one_smul,Matrix.map_mul,Matrix.map_mul,hAdj,hc,Matrix.mul_one] <;> simp

def multiLinear290 [Fintype σ] (D : σ → Matrix O I ℂ) : Matrix O I (MultiP290 σ) :=
  fun i j => ∑ a, C (D a i j) * X a

omit [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem multiLinear_zero290 [Fintype σ] (D : σ → Matrix O I ℂ) :
    multiZero290 (multiLinear290 D) = 0 := by
  ext i j
  simp [multiZero290,multiLinear290]

omit [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem multiLinear_jet290 [Fintype σ] (D : σ → Matrix O I ℂ) (a : σ) :
    multiJet290 a (multiLinear290 D) = D a := by
  classical
  ext i j
  simp only [multiJet290, multiLinear290,Matrix.map_apply,map_sum,pderiv_C_mul,map_mul,eval_C,
    pderiv_X]
  simp [Pi.single_apply]

/-- All jets share one source matrix and one fixed left-inverse pivot. -/
theorem multiCoreJets290 [Fintype σ] (B : Matrix I A (MultiP290 σ)) (J : Matrix A I ℂ)
    (F : Matrix O I ℂ) (Q : σ → Matrix O I ℂ)
    (hJ : J * multiZero290 B = 1)
    (hF : F * multiZero290 B = 0)
    (hQ : ∀ a, Q a * multiZero290 B + F * multiJet290 a B = 0) :
    ∃ W : Matrix O I (MultiP290 σ),
      multiZero290 W = F ∧ W * B = 0 ∧ ∀ a, multiJet290 a W = Q a := by
  let P := multiProjector290 B J
  let W₀ := F.map C * P
  have hP : multiZero290 P = 1 - multiZero290 B * J := multiProjector_zero290 B J hJ
  have hPB : P * B = 0 := multiProjector_mul290 B J
  have hWB : W₀ * B = 0 := by simp [W₀,Matrix.mul_assoc,hPB]
  have hWzero : multiZero290 W₀ = F := by
    have hf : multiZero290 (F.map (C : ℂ →+* MultiP290 σ)) = F := by
      ext i j
      simp [multiZero290]
    rw [show multiZero290 W₀ = F * multiZero290 P by
      change (F.map C * P).map (eval 0) = _
      rw [Matrix.map_mul]
      exact congrArg (fun l => l * multiZero290 P) hf]
    rw [hP, Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hF,Matrix.zero_mul,sub_zero]
  have hz (a : σ) : multiJet290 a W₀ * multiZero290 B + F * multiJet290 a B = 0 := by
    have hh := multiJet_mul290 a W₀ B
    rw [hWzero,hWB] at hh
    simpa [multiJet290] using hh.symm
  let D (a : σ) := Q a - multiJet290 a W₀
  have hD (a : σ) : D a * multiZero290 B = 0 := by
    change (Q a - multiJet290 a W₀) * multiZero290 B = _
    rw [Matrix.sub_mul, sub_eq_zero]
    exact add_right_cancel ((hQ a).trans (hz a).symm)
  let W₁ := multiLinear290 D * P
  have h1z : multiZero290 W₁ = 0 := by
    change (multiLinear290 D * P).map (eval 0) = _
    rw [Matrix.map_mul, show (multiLinear290 D).map (eval 0) = 0 from multiLinear_zero290 D,
      Matrix.zero_mul]
  have h1j (a : σ) : multiJet290 a W₁ = D a := by
    change multiJet290 a (multiLinear290 D * P) = _
    rw [multiJet_mul290, multiLinear_jet290, multiLinear_zero290,Matrix.zero_mul,add_zero,
      hP,Matrix.mul_sub, Matrix.mul_one,← Matrix.mul_assoc,hD,Matrix.zero_mul,sub_zero]
  refine ⟨W₀+W₁,?_,?_,?_⟩
  · have hh : multiZero290 (W₀+W₁) = multiZero290 W₀ + multiZero290 W₁ := by
      ext i j
      simp [multiZero290]
    rw [hh,hWzero,h1z,add_zero]
  · rw [Matrix.add_mul,hWB,show W₁*B=0 by simp [W₁,Matrix.mul_assoc,hPB],add_zero]
  · intro a
    have hh : multiJet290 a (W₀+W₁) = multiJet290 a W₀ + multiJet290 a W₁ := by
      ext i j
      simp [multiJet290]
    rw [hh,h1j]
    exact add_sub_cancel _ _

#print axioms multiCoreJets290
end
end RectangularH3.FortyEight.SmallWide
