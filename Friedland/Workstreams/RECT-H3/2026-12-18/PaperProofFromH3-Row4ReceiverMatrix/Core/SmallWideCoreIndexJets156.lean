import SmallWideCoreRealizedJets153
import SmallWideCoreGraphModel154

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false

private theorem eval_mul156 {m n p : Type*} [Fintype n]
    (U : Matrix m n P153) (V : Matrix n p P153) :
    atZero153 (U * V) = atZero153 U * atZero153 V := by
  simp only [atZero153, Matrix.map_mul]

variable {I A O : Type*} [Fintype I] [Fintype A] [Fintype O]
  [DecidableEq I] [DecidableEq A] [DecidableEq O]
def coreProjector156 (B : Matrix (I) (A) P153) (J : Matrix (A) (I) ℂ) :
    Matrix (I) (I) P153 :=
  let A := J.map Polynomial.C * B
  A.det • 1 - B * A.adjugate * J.map Polynomial.C

theorem coreProjector_mul156 (B : Matrix (I) (A) P153)
    (J : Matrix (A) (I) ℂ) : coreProjector156 B J * B = 0 := by
  unfold coreProjector156
  dsimp only
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, sub_self]

theorem coreProjector_atZero156 (B : Matrix (I) (A) P153)
    (J : Matrix (A) (I) ℂ) (hJ : J * atZero153 B = 1) :
    atZero153 (coreProjector156 B J) = 1 - atZero153 B * J := by
  let f := Polynomial.evalRingHom (0 : ℂ)
  let A := J.map Polynomial.C * B
  change (A.det • (1 : Matrix (I) (I) P153) - B * A.adjugate * J.map Polynomial.C).map f =
    1 - B.map f * J
  have hc : (J.map Polynomial.C).map f = J := by
    ext i j
    simp [f]
  have ha : A.map f = 1 := by
    rw [show A = _ from rfl, Matrix.map_mul, hc]
    exact hJ
  have hd : f A.det = 1 := by
    calc
      f A.det = (A.map f).det := f.map_det A
      _ = 1 := by rw [ha, Matrix.det_one]
  have hA : A.adjugate.map f = 1 := by
    change f.mapMatrix A.adjugate = 1
    rw [f.map_adjugate]
    change (A.map f).adjugate = 1
    rw [ha, Matrix.adjugate_one]
  rw [Matrix.map_sub f f.map_sub, Matrix.map_smul' f _ _ f.map_mul,
    Matrix.map_one, hd, one_smul, Matrix.map_mul, Matrix.map_mul, hA, hc, Matrix.mul_one] <;> simp

/-- All compatible quotient velocities occur as derivatives of exact
polynomial sections on a genuine product curve; no rational gauge lift
or assumption that compatible velocities are integrable. -/
theorem core_polynomial_jet156 (B : Matrix (I) (A) P153)
    (J : Matrix (A) (I) ℂ) (F Q : Matrix (O) (I) ℂ)
    (hJ : J * atZero153 B = 1)
    (hF : F * atZero153 B = 0)
    (hQ : Q * atZero153 B + F * jet153 B = 0) :
    ∃ W : Matrix (O) (I) P153,
      atZero153 W = F ∧ W * B = 0 ∧ jet153 W = Q := by
  let P := coreProjector156 B J
  let W₀ := F.map Polynomial.C * P
  have hP := coreProjector_atZero156 B J hJ
  have hPB : P * B = 0 := coreProjector_mul156 B J
  have hW₀B : W₀ * B = 0 := by simp [W₀,Matrix.mul_assoc,hPB]
  have hW₀ : atZero153 W₀ = F := by
    rw [show atZero153 W₀ = F * atZero153 P by
      rw [show W₀ = _ from rfl, eval_mul156]
      congr 1
      ext i j
      simp [atZero153]]
    rw [show atZero153 P = _ from hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hF, Matrix.zero_mul, sub_zero]
  have hz : jet153 W₀ * atZero153 B + F * jet153 B = 0 := by
    have hh := jet_mul153 W₀ B
    rw [hW₀,hW₀B] at hh
    simpa [jet153] using hh.symm
  let D := Q - jet153 W₀
  have hD : D * atZero153 B = 0 := by
    change (Q - jet153 W₀) * atZero153 B = 0
    rw [Matrix.sub_mul, sub_eq_zero]
    exact add_right_cancel (hQ.trans hz.symm)
  let W₁ := D.map Polynomial.C * P
  have hW₁B : W₁ * B = 0 := by simp [W₁,Matrix.mul_assoc,hPB]
  have hW₁ : atZero153 W₁ = D := by
    rw [show atZero153 W₁ = D * atZero153 P by
      rw [show W₁ = _ from rfl, eval_mul156]
      congr 1
      ext i j
      simp [atZero153]]
    rw [show atZero153 P = _ from hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD, Matrix.zero_mul, sub_zero]
  refine ⟨W₀ + (Polynomial.X : P153) • W₁, ?_, ?_, ?_⟩
  · ext i j
    simpa [atZero153] using congrFun (congrFun hW₀ i) j
  · rw [Matrix.add_mul, hW₀B, Matrix.smul_mul, hW₁B, smul_zero, add_zero]
  · ext i j
    have h := congrFun (congrFun hW₁ i) j
    change (W₁ i j).eval 0 = Q i j - (W₀ i j).derivative.eval 0 at h
    change ((W₀ i j) + Polynomial.X * W₁ i j).derivative.eval 0 = Q i j
    simp [Polynomial.derivative_mul,h]

theorem surjective_near156 (W : Matrix (O) (I) P153)
    (h : Function.Surjective (atZero153 W).mulVec) :
    ∀ᶠ t : ℂ in 𝓝 0, Function.Surjective (at153 t W).mulVec := by
  classical
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let D : Matrix (O) (O) P153 := W * C.map Polynomial.C
  have he (t : ℂ) : at153 t D = at153 t W * C := by
    change (W * C.map Polynomial.C).map _ = _
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp
  have hd0 : D.det.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom (0 : ℂ)) D.det ≠ 0
    rw [(Polynomial.evalRingHom (0 : ℂ)).map_det]
    change (at153 0 D).det ≠ 0
    rw [he, show at153 0 W = atZero153 W from rfl, hC, Matrix.det_one]
    exact one_ne_zero
  have hct : ContinuousAt (fun t => D.det.eval t) 0 :=
    (D.det.hasDerivAt 0).continuousAt
  filter_upwards [hct.eventually_ne hd0] with t ht
  have hu : IsUnit ((at153 t W * C).det) := by
    change (Polynomial.evalRingHom t) D.det ≠ 0 at ht
    rw [(Polynomial.evalRingHom t).map_det] at ht
    change (at153 t D).det ≠ 0 at ht
    rw [he] at ht
    exact isUnit_iff_ne_zero.mpr ht
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨C * (at153 t W * C)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]


#print axioms core_polynomial_jet156
#print axioms surjective_near156
end
end RectangularH3.FortyEight.SmallWide
