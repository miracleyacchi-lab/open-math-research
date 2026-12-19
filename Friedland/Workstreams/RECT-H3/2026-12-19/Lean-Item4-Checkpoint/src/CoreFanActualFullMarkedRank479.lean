import CoreFanFullMarkedRank477
import CoreFanActualLeftLocal458

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap MvPolynomial
noncomputable section

theorem original_full_marked_tangent_contact479 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hT : T.rank = c)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hm : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤ (literalJac293 m).rank)
    (w : Arm293 a b c r → ℂ) (hw : w ∈ ker (literalJac293 m).transpose.mulVecLin)
    (i : Fin r) :
    literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i ∈ contactImageLabel449 m T i := by
  let x := literalMarkPack294 m
  let f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun p => C (T p.1 p.2)
  have hm0 : literalMarkOf294 (x ∘ _root_.id) = m := by rw [Function.comp_id,literalMarkOf_pack294]
  have hEval : (fun p => eval x (f p)) = fun p => T p.1 p.2 := by funext p; simp [f]
  have hS : slices293 (fun p => eval x (f p))=T := by rw [hEval]; rfl
  have h := actual_left_relation_local458 _root_.id f x (by rw [hm0,hEval]; exact hf)
    (by rw [hm0]; exact hm)
    (fun n g _ _ => by rw [hS,hT]; simpa using Matrix.rank_le_card_width (slices293 g))
    w (by rw [hm0]; exact LinearMap.mem_ker.mp hw) i
  dsimp only at h
  rw [hm0,hS] at h
  have hV : (fun k : PairArm300 a b => w (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k)) =
      literalPairVelocity465 w i := by funext k; cases k <;> rfl
  rw [hV] at h
  exact h

theorem original_full_marked_contact_rank479 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (S : Submodule ℂ (Fin a × Fin b → ℂ)) (hT : T.rank = c)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hm : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤ (literalJac293 m).rank)
    (hS : ∀ i, contactImageLabel449 m T i ≤ S)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    let R := rawRadialSpan313 (literalMarkPack294 m)
    let B := actualContactPlane449 m T S R
    finrank ℂ (labelledContactTensor403
      (fun i => Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}) B) +
      r*(a+b+c) = (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank :=
  full_marked_contact_rank477 m T S hT hS
    (original_full_marked_tangent_contact479 m T hT hf hm) hInd hR

#print axioms original_full_marked_tangent_contact479
#print axioms original_full_marked_contact_rank479
end
end RectangularH3.FortyEight.SmallWide
