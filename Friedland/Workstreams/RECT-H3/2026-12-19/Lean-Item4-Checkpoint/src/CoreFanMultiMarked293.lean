import CoreFanMultiLiteral291
import CoreFanMultiGraphEval294
import SmallWideCoreActualArc156

/-! Match the multivariate quotient's graph jets with the literal selected
marked graph in CORE_FANS. The matrix and the rank-one products are not
resampled in distinct directions. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.Contact
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ} {σ : Type*} [DecidableEq σ]

omit [Fintype G] [DecidableEq G] in
private theorem multiMarked_map293 {A B : Type*} [CommRing A] [CommRing B]
    (M : Matrix (Out149 q) (PairIndex156 n p) A) (f : A →+* B) (i : Fin p) :
    (markedMatrix156 M i).map f = markedMatrix156 (M.map f) i := rfl

set_option maxHeartbeats 800000 in
theorem fan_multichart_actual_graph_partial293
    (D : Blocks149 n q R p) (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (hL : ∀ i : Fin p, i.val < k →
      P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (a : σ) (i : Fin p) (j : Col149 n) (d : Out149 q) :
    HasDerivAt (fun t : ℂ => actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
      (if i.val < k then
        (markProjMatrix156 D P i * markedMatrix156 (multiJet290 a W) i) d j else 0) 0 := by
  classical
  by_cases hi : i.val < k
  · let A := markedMatrix156 W i
    have hA : multiZero290 A = markedMatrix156 (flatCore156 (seedCore156 D)) i := by
      change (markedMatrix156 W i).map (eval 0) = _
      rw [multiMarked_map293, show W.map (eval 0) = _ from h0]
    have hJ : P i * multiZero290 A = 1 := by rw [hA]; exact hL i hi
    have H := multi_graph_actual_partial292 A (P i) hJ a d j
    have hD : (1 - multiZero290 A * P i) = markProjMatrix156 D P i := by
      rw [hA]
      rfl
    have hAE (z : σ → ℂ) : A.map (eval z) = markedMatrix156 (W.map (eval z)) i :=
      multiMarked_map293 W (eval z) i
    have hE (z : σ → ℂ) : eval z (multiGraphDenom292 A (P i)) =
        (P i * markedMatrix156 (W.map (eval z)) i).det := by
      have h := (multi_graph_eval294 A (P i) z).1
      rw [hAE] at h
      exact h
    have hN (z : σ → ℂ) : eval z (multiGraphNumer292 A (P i) d j) =
        (markProjMatrix156 D P i * markedMatrix156 (W.map (eval z)) i *
          (P i * markedMatrix156 (W.map (eval z)) i).adjugate) d j := by
      have h := (multi_graph_eval294 A (P i) z).2
      rw [hD,hAE] at h
      exact congrFun (congrFun h d) j
    have hM : multiJet290 a A = markedMatrix156 (multiJet290 a W) i := by
      ext d j
      rfl
    rw [hD,hM] at H
    have hf : (fun t : ℂ => actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d) =
        (fun t : ℂ => eval (Function.update 0 a t) (multiGraphNumer292 A (P i) d j) /
          eval (Function.update 0 a t) (multiGraphDenom292 A (P i))) := by
      funext t
      rw [actualGraph156,if_pos hi,hE,hN]
    rw [if_pos hi,hf]
    exact H
  · rw [if_neg hi]
    have hf : (fun t : ℂ => actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d) = fun _ => 0 := by
      funext t
      rw [actualGraph156,if_neg hi]
    rw [hf]
    exact hasDerivAt_const 0 0

/-- One verified set of literal marks gives all coordinate graph jets,
with the common open certifying both actual ranks and graph pivots. -/
theorem fan_core_marked_multichart293 [Fintype σ] (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (hL : ∀ i : Fin p, i.val < k →
      P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (Q : σ → coreVelocities154 D) :
    ∃ (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
      (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
      (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ)),
      let B := multiRadial291 X Y
      multiZero290 W = flatCore156 (seedCore156 D) ∧ W * B = 0 ∧
      Generic (fun z : σ → ℂ =>
        Function.Surjective (W.map (eval z)).mulVec ∧
        Function.Surjective (Bᵀ.map (eval z)).mulVec ∧
        ∀ i : Fin p, i.val < k →
          (P i * markedMatrix156 (W.map (eval z)) i).det ≠ 0) ∧
      ∀ a i j d,
        HasDerivAt (fun t : ℂ =>
          actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
          (((graphDifferential154 D (markedProject156 D P k)) (Q a)).val i j d) 0 := by
  classical
  obtain ⟨X,Y,_,W,_,_,_,h0,hWB,hj,hr⟩ :=
    fan_core_literal_multichart291 D hRad hKer hSurj Q
  have hg (i : {i : Fin p // i.val < k}) :
      Generic (fun z : σ → ℂ => (P i * markedMatrix156 (W.map (eval z)) i).det ≠ 0) := by
    let M := (P i).map (C : ℂ →+* MultiP290 σ) * markedMatrix156 W i
    have h (z : σ → ℂ) : eval z M.det =
        (P i * markedMatrix156 (W.map (eval z)) i).det := by
      have hc : ((P i).map C).map (eval z) = P i := by ext i j; simp
      rw [(eval z).map_det,RingHom.mapMatrix_apply,show M = _ from rfl,
        Matrix.map_mul,hc,multiMarked_map293]
    have hM : eval 0 M.det = 1 := by
      rw [h,show W.map (eval 0) = _ from h0,hL i i.property,Matrix.det_one]
    exact ⟨M.det,fun hz => by rw [hz,map_zero] at hM; exact zero_ne_one hM,
      fun z hz => by rwa [h z] at hz⟩
  have ho : Generic (fun z : σ → ℂ =>
      Function.Surjective (W.map (eval z)).mulVec ∧
      Function.Surjective ((multiRadial291 X Y)ᵀ.map (eval z)).mulVec ∧
      ∀ i : Fin p, i.val < k → (P i * markedMatrix156 (W.map (eval z)) i).det ≠ 0) :=
    (hr.and (generic_forall hg)).mono (fun _ hz =>
      ⟨hz.1.1,hz.1.2,fun i hi => hz.2 ⟨i,hi⟩⟩)
  refine ⟨X,Y,W,h0,hWB,ho,fun a i j d => ?_⟩
  have H := fan_multichart_actual_graph_partial293 (k:=k) D P W h0 hL a i j d
  rw [hj] at H
  change HasDerivAt _ ((markedProject156 D P k i) ((Q a).val i j) d) 0
  by_cases hi : i.val < k
  · simpa [markedProject156,hi,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,markedMatrix156,
      flatCore156, mul_comm] using H
  · simpa [markedProject156,hi] using H

#print axioms fan_multichart_actual_graph_partial293
#print axioms fan_core_marked_multichart293
end
end RectangularH3.FortyEight.SmallWide
