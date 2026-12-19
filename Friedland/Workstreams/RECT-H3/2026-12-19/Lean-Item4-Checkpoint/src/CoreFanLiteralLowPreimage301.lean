import CoreFanLiteralBorder300
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix
noncomputable section

def pairSecond301 {a b c r : ℕ} :
    Matrix (Fin b) (PairArm300 a b) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun j => Sum.elim (fun _ => 0) (fun k => if j=k then 1 else 0)

theorem pair_second_eval301 {a b c r : ℕ} (x : Arm293 a b c r → ℂ)
    (u : PairArm300 a b → ℂ) (j : Fin b) :
    ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x) *ᵥ u) j = u (.inr j) := by
  classical
  simp [pairSecond301, Matrix.mulVec,dotProduct,Fintype.sum_sum_type,apply_ite (eval x),ite_mul]

/-- Here the contact subspace is supplied as a kernel of Q_S. The nested
kernel is precisely its true tangent preimage, not an unrelated plane. -/
theorem literal_low_preimage301 {a b c r : ℕ} {J : Type*} [Fintype J]
    (A : Matrix J (Fin a × Fin b) (MvPolynomial (Arm293 a b c r) ℂ)) (i : Fin r) :
    ∃ d : ℕ, ∃ Q : Matrix (Fin d) (Fin b) (MvPolynomial (Arm293 a b c r) ℂ),
      Generic (fun x =>
        ker (Q.map (eval x)).mulVecLin =
          ((ker (A.map (eval x)).mulVecLin).comap
            ((pairPoly300 i).map (eval x)).mulVecLin).map
              ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x)).mulVecLin) := by
  obtain ⟨d,Q,h⟩ := fan_polynomial_projected_kernel287 (A * pairPoly300 i)
    (pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r))
  refine ⟨d,Q,h.mono fun x hx => ?_⟩
  rw [Matrix.map_mul, Matrix.mulVecLin_mul, LinearMap.ker_comp] at hx
  exact hx

#print axioms pair_second_eval301
#print axioms literal_low_preimage301
end
end RectangularH3.FortyEight.SmallWide
