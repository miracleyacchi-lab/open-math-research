import X2MassStripeQuotientLift1352
import X2SameMarkerPhysicalH0Saturation1352

namespace RectangularH3.X2
open Submodule Module LinearMap RectangularH3.X1
open scoped Classical

variable {k F Q T C Q' S I J R WPi Wj WCj : Type*} [Field k] [Infinite k]
  [Fintype F] [Fintype Q] [Fintype T] [Fintype C] [Fintype I] [Fintype J] [Fintype R]

omit [Infinite k] in
/-- Build the physical saturated leading Y with the exceptional donor
literally fixed. Outgoing kernel selection is left until *after* this Y
is known; changing that kernel then does not change the rank witness. -/
theorem x2_augmented_leading_fixed_Y2113
    (D : LiteralDonor0134 k F (Q⊕T) I J) (D' : LiteralDonor0134 k C (Q'⊕S) I J)
    (wp : WPi → F → k) (v : Wj → C → k) (vc : WCj → C → k) (s₀ : k)
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r∉Set.range a)
    (l₀ : F) (h₀ : l₀∉Set.range a) (t : J ↪ F)
    (hs : Function.Injective (D.slope ∘ Sum.inl))
    (hv : ∀ f,D.speed (.inl f)=D.slope (.inl f))
    (hz : ∀ j,D.z (.inl (t j))=Pi.basisFun k J j)
    (s : Finset C)
    (hsize : finrank k (I→k) ≤ finrank k (F⊕(Q⊕T)→k))
    (hquot : finrank k ((I→k) ⧸ Submodule.span k
      (Set.range (fun l : s => D'.y (.inl l.val)))) ≤ finrank k (Option R→k)) :
    ∃ Y : (F⊕(Q⊕T)→k) →ₗ[k] (I→k),
      let A := { D with y := fun l => Y (Pi.basisFun k (F⊕(Q⊕T)) l) }
      Function.Surjective Y ∧
      Submodule.span k (Set.range (literalCoreColumn0134 A D' (massStripeW1352 a b) wp s₀ v vc)) ⊔
        s.sup (fun l : C => (freeThirdColumn0134 (J:=J) (D'.y (.inl l))).range) = ⊤ := by
  classical
  let aa : R ↪ F⊕(Q⊕T) := a.trans ⟨Sum.inl, Sum.inl_injective⟩
  have hbase : Sum.inl l₀ ∉ Set.range aa := by
    rintro ⟨r,hr⟩
    exact h₀ ⟨r,Sum.inl.inj hr⟩
  let y := fun l : C => D'.y (.inl l)
  let B' := Submodule.span k (Set.range (fun l : s => y l.val))
  obtain ⟨Y,hY,L,hL,hColour⟩ :=
    mass_stripe_quotient_lift1352 aa (.inl l₀) hbase B' hsize hquot
  let A := {D with y := fun l => Y (Pi.basisFun k (F⊕(Q⊕T)) l)}
  refine ⟨Y,hY,?_⟩
  apply same_marker_physical_H0_saturation1352 A D' (massStripeW1352 a b) wp s₀ v vc y s
    a b hb t hs hv hz (fun r => Submodule.subset_span ⟨r,rfl⟩) L hL
  intro f
  change B'.mkQ (Y (Pi.basisFun k (F⊕(Q⊕T)) (.inl f))) = _
  rw [hColour]
  congr 1
  unfold massStripeY1352
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp [aa]

#print axioms x2_augmented_leading_fixed_Y2113
end RectangularH3.X2
