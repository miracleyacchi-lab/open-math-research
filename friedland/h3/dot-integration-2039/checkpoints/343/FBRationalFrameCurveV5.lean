import FBRationalFrameRemainder
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Source candidate for the exact conversion of the actual frame numerator
   identity to the rational-curve nonvanishing interface. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K I N J : Type*} [Field K] [Fintype N] [DecidableEq N]

/-- The literal actual frame polynomial, prescribed first-order quotient
    outputs, and private/shared record polynomial columns give an exact
    rational curve with the desired first-order slope. Nonzero det at zero
    is checked on the actual frame, not assumed of arbitrary normals. -/
theorem rational_frame_curve_coefficients
    (M0 M1 M2 : Matrix N N K) (F0 G : Matrix I N K) (P0 P1 P2 : Matrix N J K)
    (baseFrame : M0.det≠0) :
    let t : Polynomial K := Polynomial.X
    let M := M0.map Polynomial.C+t•M1.map Polynomial.C+t^2•M2.map Polynomial.C
    let H := F0.map Polynomial.C*M0.map Polynomial.C +
      t•(G.map Polynomial.C*M0.map Polynomial.C+F0.map Polynomial.C*M1.map Polynomial.C)
    let P := P0.map Polynomial.C+t•P1.map Polynomial.C+t^2•P2.map Polynomial.C
    let den := M.det
    let numerator := H*M.adjugate*P
    ∃ num : I×J→Polynomial K,
      den.eval 0≠0 ∧
      (∀ i j,(num (i,j)).eval 0=den.eval 0*(F0*P1+G*P0) i j) ∧
      (∀ x : K, den.eval x≠0 → ∀ i j,
        (numerator i j).eval x / den.eval x = (F0*P0) i j + x*(num (i,j)).eval x/den.eval x) := by
  dsimp only
  let t : Polynomial K := Polynomial.X
  let M := M0.map Polynomial.C+t•M1.map Polynomial.C+t^2•M2.map Polynomial.C
  let H := F0.map Polynomial.C*M0.map Polynomial.C+t•(G.map Polynomial.C*M0.map Polynomial.C+F0.map Polynomial.C*M1.map Polynomial.C)
  let P := P0.map Polynomial.C+t•P1.map Polynomial.C+t^2•P2.map Polynomial.C
  let den := M.det
  let numerator := H*M.adjugate*P
  obtain ⟨C,eq⟩ := rational_frame_numerator_remainder t
      (M0.map Polynomial.C) (M1.map Polynomial.C) (M2.map Polynomial.C)
      (F0.map Polynomial.C) (G.map Polynomial.C) (P0.map Polynomial.C) (P1.map Polynomial.C) (P2.map Polynomial.C)
  let num : I×J→Polynomial K := fun i => den*Polynomial.C ((F0*P1+G*P0) i.1 i.2)+t*C i.1 i.2
  have hM : M.map (Polynomial.evalRingHom 0)=M0 := by
    ext i j
    simp [M,t,Matrix.smul_apply,smul_eq_mul]
  have hd0 : den.eval 0=M0.det := by
    change (Polynomial.evalRingHom 0) M.det=M0.det
    rw [RingHom.map_det]
    change (M.map (Polynomial.evalRingHom 0)).det=M0.det
    rw [hM]
  refine ⟨num,by rw [hd0]; exact baseFrame,?_,?_⟩
  · intro i j
    simp only [num,t,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,zero_mul,add_zero]
    rfl
  intro x hx i j
  have e := congrArg (fun A : Matrix I J (Polynomial K) => (A i j).eval x) eq
  change (numerator i j).eval x = _ at e
  have evprod (U:Matrix I N K) (V:Matrix N J K) :
      ((U.map Polynomial.C*V.map Polynomial.C) i j).eval x=(U*V) i j := by
    change (Polynomial.evalRingHom x) (∑ n:N,Polynomial.C (U i n)*Polynomial.C (V n j)) = _
    rw [map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul]
    change (Polynomial.C (U i n)).eval x*(Polynomial.C (V n j)).eval x=_
    simp only [Polynomial.eval_C]
  have ep0:=evprod F0 P0
  have ep1:=evprod F0 P1
  have eg0:=evprod G P0
  change (numerator i j).eval x = (den*((F0.map Polynomial.C*P0.map Polynomial.C) i j+
    t*((F0.map Polynomial.C*P1.map Polynomial.C) i j+(G.map Polynomial.C*P0.map Polynomial.C) i j))+
    t^2*C i j).eval x at e
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,t,Polynomial.eval_X,
    ep0,ep1,eg0] at e
  have eqEval : (numerator i j).eval x = den.eval x*((F0*P0) i j+x*(F0*P1+G*P0) i j)+x^2*(C i j).eval x := by
    simpa only [Matrix.add_apply] using e
  rw [eqEval]
  simp only [num,t,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  field_simp [hx] <;> ring

#print axioms rational_frame_curve_coefficients
end RectangularH3.FBOriginalV24
