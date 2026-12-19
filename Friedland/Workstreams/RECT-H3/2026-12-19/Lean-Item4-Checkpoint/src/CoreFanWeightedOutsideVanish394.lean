import CoreFanWeightedActualMove392
import CoreFanWeightedImageRange393
import CoreFanWeightedLiteralDual378

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix BigOperators
noncomputable section
variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_outside_vanish394 (e : I ⊕ J ≃ Fiber293 a b c)
    (t : T → Fin r) (hD : fanRawPolyDen307 (r:=r) e≠0)
    (hab : a≤b) (outside : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : A ⊕ J → ℂ =>
      ∀ (G : Module.Dual ℂ V), G≠0 →
        G ∈ (extendedContact308 Sum.inl (fanRawWord307 e) x).dualAnnihilator →
        (∀ i, G∈(range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin).dualAnnihilator) →
        ∀ u : FanRelCols372 T a b c r → ℂ,
          ((fanWeightedActualRel372 Sum.inl (fanRawWord307 e) t).map (eval x))*ᵥ u=0 →
          ∀ o : Fin r, o ∉ Set.range t → u (.inr o)=0) := by
  apply ((fan_weighted_literal_no_outside378 e t hD hab outside).and
    (fan_weighted_actual_move392 (fanRawWord307 e) t)).mono
  intro x hx G hG hZ hZi u hu o ho
  obtain ⟨g,rfl⟩ := (dotProductEquiv ℂ (Fin a × Fin b)).surjective G
  refine hx.1 _ hG ?_ ⟨u,hu⟩ o ho
  intro w j hj hn v
  let U (i : T) := ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ Sum.inl))) *ᵥ
    (fun k => w.val (.inl (i,k)))
  have hU (i : T) : U i ∈ extendedContact308 Sum.inl (fanRawWord307 e) x ∧
    U i ∈ range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin :=
    fan_weighted_relation_tangent393 Sum.inl (fanRawWord307 e) t x w.val w.property i
  have hsum := ((fan_weighted_relation_kernel376 Sum.inl (fanRawWord307 e) t x w.val).mp w.property).2
  change g ⬝ᵥ (fun p => x (.inl (j,.inl p.1))*v p.2)=0
  refine hx.2 j hj g U (fun k => -w.val (.inr k)) (fun i => ⟨hZ,hZi i⟩) hZ hU ?_ (neg_ne_zero.mpr hn) v
  simp only [neg_smul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left hsum

#print axioms fan_weighted_outside_vanish394
end
end RectangularH3.FortyEight.SmallWide
