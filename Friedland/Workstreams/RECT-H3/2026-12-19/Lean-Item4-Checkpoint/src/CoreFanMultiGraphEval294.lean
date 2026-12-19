import CoreFanMultiGraph292

/-! Read back the multivariate graph polynomial data at any point before
specializing to the dependent grouped mark labels. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
universe u v
variable {σ : Type v} {I O : Type u} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

theorem multi_graph_eval294 (B : Matrix O I (MultiP290 σ)) (J : Matrix I O ℂ)
    (z : σ → ℂ) :
    eval z (multiGraphDenom292 B J) = (J * B.map (eval z)).det ∧
    (multiGraphNumer292 B J).map (eval z) =
      (1 - multiZero290 B * J) * B.map (eval z) * (J * B.map (eval z)).adjugate := by
  let A := J.map C * B
  have hConst {m n : Type u} (M : Matrix m n ℂ) :
      (M.map (C : ℂ →+* MultiP290 σ)).map (eval z) = M := by ext i j; simp
  have hA : A.map (eval z) = J * B.map (eval z) := by
    change (J.map C * B).map (eval z) = _
    rw [Matrix.map_mul,hConst]
  have hAdj : A.adjugate.map (eval z) = (J * B.map (eval z)).adjugate := by
    change (eval z).mapMatrix A.adjugate = _
    rw [(eval z).map_adjugate,RingHom.mapMatrix_apply,hA]
  constructor
  · change eval z A.det = _
    rw [(eval z).map_det,RingHom.mapMatrix_apply,hA]
  · let P : Matrix O O (MultiP290 σ) := (1 - multiZero290 B * J).map C
    let U : Matrix O I (MultiP290 σ) := P * B
    change (U * A.adjugate).map (eval z) = _
    rw [Matrix.map_mul,show U = _ from rfl,Matrix.map_mul,show P = _ from rfl,hConst,hAdj]

#print axioms multi_graph_eval294
end
end RectangularH3.FortyEight.SmallWide
