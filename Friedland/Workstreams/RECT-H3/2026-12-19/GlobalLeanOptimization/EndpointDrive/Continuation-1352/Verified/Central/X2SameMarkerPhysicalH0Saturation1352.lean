import X2SameMarkerMassStripe1352
import X2ActualCommonH0Slice1034
import X2ExceptionalSlice0945

namespace RectangularH3.X2
open RectangularH3.X1 Module Submodule

variable {k F Q T C Q' S W WP U UC I J E R : Type*} [Field k]
variable [Fintype F] [Fintype C] [Fintype J] [Fintype R] [DecidableEq F]

/-- Direct §8.51 saturation on one literal source pair and its original
exceptional basic bank. The quotient colouring, W rows, and chosen
third-coordinate labels come from that source pair. No independent H₀
or second projected frame is used in the Hall clause. -/
theorem same_marker_physical_H0_saturation1352
    (D : LiteralDonor0134 k F (Q⊕T) I J) (D' : LiteralDonor0134 k C (Q'⊕S) I J)
    (w : W → F → k) (wp : WP → F → k) (s₀ : k)
    (v : U → C → k) (vc : UC → C → k)
    (y : E → I → k) (exc : Finset E)
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r ∉ Set.range a)
    (t : J ↪ F)
    (hs : Function.Injective (D.slope ∘ Sum.inl))
    (hspeed : ∀ l, D.speed (.inl l) = D.slope (.inl l))
    (hz : ∀ j, D.z (.inl (t j)) = Pi.basisFun k J j)
    (hw : ∀ r, massStripeW1352 a b r ∈ Submodule.span k (Set.range w))
    (L : (Option R → k) →ₗ[k] ((I → k) ⧸ Submodule.span k (Set.range (fun l : exc => y l))))
    (hL : Function.Surjective L)
    (hColour : ∀ l : F, (Submodule.span k (Set.range (fun l : exc => y l))).mkQ (D.y (.inl l)) =
      L (massStripeY1352 a l)) :
    Submodule.span k (Set.range (literalCoreColumn0134 D D' w wp s₀ v vc)) ⊔
      exc.sup (fun l => (freeThirdColumn0134 (J:=J) (y l)).range) = ⊤ := by
  classical
  let B := Submodule.span k (Set.range (fun l : exc => y l))
  let H₀ := Submodule.span k (Set.range (literalCoreColumn0134 D D' w wp s₀ v vc))
  let Y (j : J) : Option R → I → k := fun m => m.elim (D.y (.inl (t j)))
    (fun r => easyOriginalDivided0945 (D.y ∘ Sum.inl) (D.slope ∘ Sum.inl) id (t j)
      (massStripeW1352 a b r))
  have hbank := x2_literal_easy_bank_in_actual_H01034 D D' w wp s₀ v vc
    (Submodule.span k (Set.range w)) hspeed le_rfl
  apply exceptional_saturation_of_slice_quotient0945 y exc H₀ Y
  · intro j m
    cases m with
    | none =>
      rw [← hz j]
      exact hbank (Submodule.subset_span ⟨Sum.inl (t j),rfl⟩)
    | some r =>
      rw [← hz j]
      exact hbank (Submodule.subset_span ⟨Sum.inr (t j,⟨_,hw r⟩),rfl⟩)
  · intro j
    let X : Option R → Option R → k := fun m => m.elim (massStripeY1352 a (t j))
      (fun r => easyOriginalDivided0945 (massStripeY1352 a) (D.slope ∘ Sum.inl) id (t j)
        (massStripeW1352 a b r))
    have hX : Function.Surjective (Fintype.linearCombination k X) :=
      same_marker_mass_stripe_onto1352 a b hb _ hs (t j)
    have hProj (m : Option R) : B.mkQ (Y j m) = L (X m) := by
      cases m with
      | none => exact hColour (t j)
      | some r =>
        change B.mkQ (easyOriginalDivided0945 _ _ _ _ _) = L (easyOriginalDivided0945 _ _ _ _ _)
        have hC (l : F) : B.mkQ (D.y (.inl l)) = L (massStripeY1352 a l) := hColour l
        simp only [easyOriginalDivided0945,map_sum,map_smul,Function.comp_apply,hC]
    change Function.Surjective (Fintype.linearCombination k (fun m => B.mkQ (Y j m)))
    intro z
    obtain ⟨e,rfl⟩ := hL z
    obtain ⟨x,hx⟩ := hX e
    refine ⟨x,?_⟩
    simpa only [Fintype.linearCombination_apply,hProj,map_sum,map_smul] using congrArg L hx

#print axioms same_marker_physical_H0_saturation1352
end RectangularH3.X2
