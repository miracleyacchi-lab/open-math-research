import ProjectivePhysicalRecordJet143
import ProjectiveAnchoredConormal143
namespace RectangularH3.Projective
open Matrix Polynomial
noncomputable section

theorem actual_owner_pair_affine_coeff143 (x dx y dy : ℂ) :
    ((C x + X*C dx)*(C y+X*C dy)).coeff 1=dx*y+x*dy := by
  rw [show (C x + X*C dx)*(C y+X*C dy) =
    C (x*y)+X*C (dx*y+x*dy)+X^2*C (dx*dy) by
      rw [Polynomial.C_add,Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul]
      ring]
  simp [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]

theorem actual_owner_basis_affine_coeff143 {I A B C W T V R : Type*}
    (sel : R ↪ A × B) (label : R → I)
    (base : Matrix (A × B) (A × B) ℂ)
    (S : Matrix W (A × B) ℂ) (E : Matrix (A × B) T ℂ)
    (frame : V → Matrix W W ℂ) (gauge : V → Matrix (A × B) (A × B) ℂ)
    (dx : V → R → A → ℂ) (dy : V → R → B → ℂ)
    (s : MarkedState141 ℂ I A B C) (v : V) (arc : MarkedState141 ℂ[X] I A B C)
    (hArcX : ∀ t i a, (arc.at t).x (label i) a=s.x (label i) a+t*dx v i a)
    (hArcY : ∀ t i a, (arc.at t).y (label i) a=s.y (label i) a+t*dy v i a) :
    pCoeff 1 (physicalRecordDirections143 sel label (base.map Polynomial.C) (S.map Polynomial.C)
      (E.map Polynomial.C) (fun w => (frame w).map Polynomial.C)
      (fun w => (gauge w).map Polynomial.C)
      (fun w r i => Polynomial.C (dx w r i)) (fun w r j => Polynomial.C (dy w r j)) arc).basis =
      (physicalRecordDirections143 sel label base S E frame gauge dx dy s).owner v := by
  classical
  have hx (i : R) (a : A) : arc.x (label i) a=Polynomial.C (s.x (label i) a)+X*Polynomial.C (dx v i a) := by
    apply Polynomial.funext
    intro t
    simpa [Polynomial.eval_add,Polynomial.eval_mul] using hArcX t i a
  have hy (i : R) (a : B) : arc.y (label i) a=Polynomial.C (s.y (label i) a)+X*Polynomial.C (dy v i a) := by
    apply Polynomial.funext
    intro t
    simpa [Polynomial.eval_add,Polynomial.eval_mul] using hArcY t i a
  ext i j
  by_cases h : j ∈ Set.range sel
  · let r := Classical.choose h
    change ((if h' : j ∈ Set.range sel then
      arc.x (label (Classical.choose h')) i.1 * arc.y (label (Classical.choose h')) i.2
      else Polynomial.C (base i j))).coeff 1 =
        if h' : j ∈ Set.range sel then dx v (Classical.choose h') i.1 * s.y (label (Classical.choose h')) i.2 +
          s.x (label (Classical.choose h')) i.1 * dy v (Classical.choose h') i.2 else 0
    rw [dif_pos h,dif_pos h,hx,hy]
    simpa only [r] using
      actual_owner_pair_affine_coeff143 (s.x (label r) i.1) (dx v r i.1) (s.y (label r) i.2) (dy v r i.2)
  · change ((if h' : j ∈ Set.range sel then
      arc.x (label (Classical.choose h')) i.1 * arc.y (label (Classical.choose h')) i.2
      else Polynomial.C (base i j))).coeff 1 =
        if h' : j ∈ Set.range sel then dx v (Classical.choose h') i.1 * s.y (label (Classical.choose h')) i.2 +
          s.x (label (Classical.choose h')) i.1 * dy v (Classical.choose h') i.2 else 0
    simp [h]
#print axioms actual_owner_basis_affine_coeff143
end
end RectangularH3.Projective
