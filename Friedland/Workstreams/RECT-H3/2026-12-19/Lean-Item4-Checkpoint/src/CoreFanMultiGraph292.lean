import CoreFanMultiPivot290
import CoreFanRecordPartial286
import Mathlib.Analysis.Complex.Basic

/-! Exact graph readout derivatives of one multivariate quotient chart.
The derivative of the adjugate drops out because the numerator's left
factor is zero at the seed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
universe u v
variable {σ : Type v} {I O : Type u} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def multiGraphNumer292 (B : Matrix O I (MultiP290 σ)) (J : Matrix I O ℂ) :
    Matrix O I (MultiP290 σ) :=
  (1 - multiZero290 B * J).map C * B * (J.map C * B).adjugate

def multiGraphDenom292 (B : Matrix O I (MultiP290 σ)) (J : Matrix I O ℂ) : MultiP290 σ :=
  (J.map C * B).det

set_option maxHeartbeats 800000 in
theorem multi_graph_jet292 (B : Matrix O I (MultiP290 σ)) (J : Matrix I O ℂ)
    (hJ : J * multiZero290 B = 1) (a : σ) :
    eval 0 (multiGraphDenom292 B J) = 1 ∧
    multiZero290 (multiGraphNumer292 B J) = 0 ∧
    multiJet290 a (multiGraphNumer292 B J) =
      (1 - multiZero290 B * J) * multiJet290 a B := by
  classical
  let P := 1 - multiZero290 B * J
  let A := J.map C * B
  have hconst {l m : Type u} (U : Matrix l m ℂ) :
      multiZero290 (U.map (C : ℂ →+* MultiP290 σ)) = U := by
    ext l m
    simp [multiZero290]
  have heval {l m n : Type u} [Fintype m]
      (U : Matrix l m (MultiP290 σ)) (V : Matrix m n (MultiP290 σ)) :
      multiZero290 (U*V) = multiZero290 U * multiZero290 V := by
    unfold multiZero290
    rw [Matrix.map_mul]
  have hA : multiZero290 A = 1 := by
    change multiZero290 (J.map C * B) = 1
    rw [heval (J.map C) B,hconst,hJ]
  have hd : eval 0 (multiGraphDenom292 B J) = 1 := by
    change eval 0 A.det = 1
    rw [(eval (0 : σ → ℂ)).map_det,RingHom.mapMatrix_apply]
    change (multiZero290 A).det = 1
    rw [hA,Matrix.det_one]
  have ha : multiZero290 A.adjugate = 1 := by
    change (eval (0 : σ → ℂ)).mapMatrix A.adjugate = 1
    rw [RingHom.map_adjugate]
    change (multiZero290 A).adjugate = 1
    rw [hA,Matrix.adjugate_one]
  have hP : P * multiZero290 B = 0 := by
    change (1 - multiZero290 B * J) * multiZero290 B = 0
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hJ,Matrix.mul_one,sub_self]
  have hp : multiZero290 (P.map C * B) = 0 := by rw [heval (P.map C) B,hconst,hP]
  refine ⟨hd,?_,?_⟩
  · change multiZero290 ((P.map C * B) * A.adjugate) = _
    rw [heval (P.map C * B) A.adjugate,hp,Matrix.zero_mul]
  · have hC : multiJet290 a (P.map C) = 0 := by
      ext i j
      simp [multiJet290]
    change multiJet290 a ((P.map C * B) * A.adjugate) = _
    rw [multiJet_mul290,ha,Matrix.mul_one,hp,Matrix.zero_mul,add_zero,
      multiJet_mul290,hC,hconst,Matrix.zero_mul,zero_add]

theorem multi_graph_actual_partial292 [DecidableEq σ] (B : Matrix O I (MultiP290 σ))
    (J : Matrix I O ℂ) (hJ : J * multiZero290 B = 1) (a : σ) (i : O) (j : I) :
    HasDerivAt (fun t : ℂ => eval (Function.update 0 a t) (multiGraphNumer292 B J i j) /
      eval (Function.update 0 a t) (multiGraphDenom292 B J))
        (((1 - multiZero290 B * J) * multiJet290 a B : Matrix O I ℂ) i j) 0 := by
  obtain ⟨hd,hN,hJ⟩ := multi_graph_jet292 B J hJ a
  have hn : eval 0 (multiGraphNumer292 B J i j) = 0 :=
    congrFun (congrFun hN i) j
  have hj : eval 0 (pderiv a (multiGraphNumer292 B J i j)) =
      ((1 - multiZero290 B * J) * multiJet290 a B : Matrix O I ℂ) i j :=
    congrFun (congrFun hJ i) j
  have hm : Function.update (0 : σ → ℂ) a 0 = 0 := Function.update_eq_self a (0 : σ → ℂ)
  have hden : eval (Function.update (0 : σ → ℂ) a 0) (multiGraphDenom292 B J) ≠ 0 := by
    rw [hm,hd]
    exact one_ne_zero
  have H := (fanRecordPolyPartial286 (0 : σ → ℂ) a (multiGraphNumer292 B J i j)).fun_div
    (fanRecordPolyPartial286 (0 : σ → ℂ) a (multiGraphDenom292 B J)) hden
  simpa only [Pi.zero_apply,hm,hd,hn,hj,mul_one,zero_mul,sub_zero,one_pow,div_one] using H

#print axioms multi_graph_jet292
#print axioms multi_graph_actual_partial292
end
end RectangularH3.FortyEight.SmallWide
