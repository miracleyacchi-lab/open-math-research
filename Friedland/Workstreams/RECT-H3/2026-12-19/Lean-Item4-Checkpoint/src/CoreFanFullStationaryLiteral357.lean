import CoreFanFullStationaryArc356
import CoreFanLiteralRankOpen294

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial RectangularH3.Projective.MotionLift
noncomputable section

def affineMarks357 {a b c r : ℕ} (m v : Mark293 a b c r) (t : ℂ) : Mark293 a b c r :=
  ⟨fun i j => m.x i j+t*v.x i j,fun i j => m.y i j+t*v.y i j,
    fun i j => m.z i j+t*v.z i j⟩

def markLine357 (z u : ℂ) : ℂ[X] := C z + X*C u

def literalJacArc357 {a b c r : ℕ} (m v : Mark293 a b c r) :
    Matrix (Arm293 a b c r) (Fiber293 a b c) ℂ[X] :=
  Matrix.of fun p q => match p.2 with
    | .inl i => if i=q.1.1 then
      markLine357 (m.y p.1 q.1.2) (v.y p.1 q.1.2) *
      markLine357 (m.z p.1 q.2) (v.z p.1 q.2) else 0
    | .inr (.inl j) => if j=q.1.2 then
      markLine357 (m.x p.1 q.1.1) (v.x p.1 q.1.1) *
      markLine357 (m.z p.1 q.2) (v.z p.1 q.2) else 0
    | .inr (.inr k) => if k=q.2 then
      markLine357 (m.x p.1 q.1.1) (v.x p.1 q.1.1) *
      markLine357 (m.y p.1 q.1.2) (v.y p.1 q.1.2) else 0

def literalJacVelocity357 {a b c r : ℕ} (m v : Mark293 a b c r) :
    Matrix (Arm293 a b c r) (Fiber293 a b c) ℂ :=
  Matrix.of fun p q => match p.2 with
    | .inl i => if i=q.1.1 then
      m.y p.1 q.1.2*v.z p.1 q.2+v.y p.1 q.1.2*m.z p.1 q.2 else 0
    | .inr (.inl j) => if j=q.1.2 then
      m.x p.1 q.1.1*v.z p.1 q.2+v.x p.1 q.1.1*m.z p.1 q.2 else 0
    | .inr (.inr k) => if k=q.2 then
      m.x p.1 q.1.1*v.y p.1 q.1.2+v.x p.1 q.1.1*m.y p.1 q.1.2 else 0

theorem literal_jac_arc_at357 {a b c r : ℕ} (m v : Mark293 a b c r) (t : ℂ) :
    atParam (literalJacArc357 m v) t=literalJac293 (affineMarks357 m v t) := by
  ext ⟨t₀,j|k|l⟩ p <;>
    simp only [atParam, Matrix.map_apply,literalJacArc357,literalJac293,Matrix.of_apply] <;>
    split_ifs <;> simp [markLine357,affineMarks357] <;> ring

private theorem markLine_mul_coeff357 (a u b v : ℂ) :
    (markLine357 a u*markLine357 b v).coeff 1=a*v+u*b := by
  have h : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} := by decide
  simp [markLine357,Polynomial.coeff_mul,h]

theorem literal_jac_arc_velocity357 {a b c r : ℕ} (m v : Mark293 a b c r) :
    pCoeff 1 (literalJacArc357 m v)=literalJacVelocity357 m v := by
  ext ⟨t₀,j|k|l⟩ p <;>
    simp only [pCoeff,literalJacArc357,literalJacVelocity357,Matrix.of_apply] <;>
    split_ifs <;> simp only [markLine_mul_coeff357,Polynomial.coeff_zero]

/-- A genuine literal incidence curve realizes every actual linearized
conormal tangent. The selected pair is stationary on the entire arc. -/
theorem stationary_pair_literal_arc357 {a b c r : ℕ} (m v : Mark293 a b c r)
    (i : Fin r) (hx : v.x i=0) (hy : v.y i=0)
    (f g : Matrix (Fiber293 a b c) Unit ℂ)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hf : literalJac293 m*f=0)
    (hg : literalJacVelocity357 m v*f+literalJac293 m*g=0) :
    ∃ (N : Matrix (Fiber293 a b c) Unit ℂ[X]) (d : ℂ[X]),
      d.eval 0=1 ∧ pCoeff 0 N=f ∧ pCoeff 1 N=d.coeff 1 • f+g ∧
      ∀ t, d.eval t≠0 → (affineMarks357 m v t).x i=m.x i ∧
        (affineMarks357 m v t).y i=m.y i ∧
        literalJac293 (affineMarks357 m v t)*((d.eval t)⁻¹ • atParam N t)=0 := by
  let F := literalJacArc357 m v
  have hF0 : atParam F 0=literalJac293 m := by
    rw [show F=literalJacArc357 m v from rfl,literal_jac_arc_at357]
    congr 1
    cases m
    simp [affineMarks357]
  obtain ⟨N,d,hd,h0,h1,hN⟩ := genuine_polynomial_incidence_arc356 F f g (fun _ => True)
    (fun t _ => by rw [hF0]; exact (literal_jac_arc_at357 m v t).symm ▸ hMax _)
    (by rwa [hF0]) (by rw [hF0,show F=literalJacArc357 m v from rfl,literal_jac_arc_velocity357]; exact hg)
  refine ⟨N,d,hd,h0,h1,fun t ht => ⟨?_,?_,?_⟩⟩
  · funext k
    have hh := congrFun hx k
    simp [affineMarks357,hh]
  · funext k
    have hh := congrFun hy k
    simp [affineMarks357,hh]
  · rw [← literal_jac_arc_at357]
    exact hN t trivial ht

#print axioms stationary_pair_literal_arc357
end
end RectangularH3.FortyEight.SmallWide
