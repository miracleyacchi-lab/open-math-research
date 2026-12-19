import CoreFanWordOuter419
import CoreFanActualTensorUpper417

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

def movingRadials421 {a b c r : ℕ} (m v : Mark293 a b c r) :
    Matrix (Fin a × Fin b) (Fin r) (Polynomial ℂ) :=
  Matrix.of fun p i => markLine357 (m.x i p.1) (v.x i p.1) * markLine357 (m.y i p.2) (v.y i p.2)

theorem moving_radials_at421 {a b c r : ℕ} (m v : Mark293 a b c r) (t : ℂ) (i : Fin r) :
    (atParam (movingRadials421 m v) t).col i =
      literalRadial302 (literalMarkPack294 (affineMarks357 m v t)) i := by
  funext p
  simp [movingRadials421,atParam,literalRadial302,literalMarkOf_pack294,markLine357,affineMarks357]
  ring

theorem moving_radials_coeff421 {a b c r : ℕ} (m v : Mark293 a b c r) (i : Fin r) :
    (pCoeff 1 (movingRadials421 m v)).col i=literalPairMatrix362 m i *ᵥ pairMotion362 v i := by
  funext p
  rw [literal_pair_read362]
  have h : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  change (markLine357 (m.x i p.1) (v.x i p.1)*markLine357 (m.y i p.2) (v.y i p.2)).coeff 1=_
  simp [markLine357,Polynomial.coeff_mul,h,pairMotion362]
  ring

/-- An outer-flag section differentiated in a genuine pair-motion
direction still kills the original radial span. This permits the
upper bound to be formulated in the radial quotient, not in a
larger space with a spurious rank charge. -/
theorem contact_radial_zero_jet421 {a b c r : ℕ}
    (m v : Mark293 a b c r) (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ))
    (hPath : (movingRadials421 m v).transpose*V=0)
    (hBase : ∀ i, (atParam V 0).col () ⬝ᵥ
      (literalPairMatrix362 m i *ᵥ pairMotion362 v i)=0) :
    ∀ w ∈ rawRadialSpan313 (literalMarkPack294 m), (pCoeff 1 V).col () ⬝ᵥ w=0 := by
  let R := movingRadials421 m v
  let g := (atParam V 0).col ()
  let dg := (pCoeff 1 V).col ()
  have he := congrArg (pCoeff 1) hPath
  rw [pCoeff_mul_one,coeff_zero_matrix132,coeff_zero_matrix132] at he
  have h0 : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  have ht : atParam R.transpose 0=(atParam R 0).transpose := rfl
  have ht' : pCoeff 1 R.transpose=(pCoeff 1 R).transpose := rfl
  change pCoeff 1 R.transpose*atParam V 0+atParam R.transpose 0*pCoeff 1 V=0 at he
  rw [ht,ht'] at he
  have hRad (i : Fin r) : dg ⬝ᵥ literalRadial302 (literalMarkPack294 m) i=0 := by
    have hh := congrFun (congrFun he i) ()
    change (pCoeff 1 R).col i ⬝ᵥ g + (atParam R 0).col i ⬝ᵥ dg = 0 at hh
    rw [dotProduct_comm _ g,dotProduct_comm _ dg,
      moving_radials_coeff421,moving_radials_at421,h0,hBase,zero_add] at hh
    exact hh
  let f := dotProductEquiv ℂ (Fin a × Fin b) dg
  have hSpan : rawRadialSpan313 (literalMarkPack294 m) ≤ ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr (hRad i))
  exact fun w hw => LinearMap.mem_ker.mp (hSpan hw)

#print axioms contact_radial_zero_jet421
end
end RectangularH3.FortyEight.SmallWide
