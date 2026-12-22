import X2MassStripeQuotientLift1352
import X2SameYOwnerIntersection0245
import X2H0LiteralBanks0134

namespace RectangularH3.X2
open Submodule Module LinearMap
open scoped Classical
variable {k H F E I R : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [Fintype F] [Fintype E] [Fintype I] [Fintype R]

/-- Same physical source basis realizes the projected stripe colouring
and both adjacent intersections. The ambient Next/Out are *constructed*
from the chosen physical basis; this does not claim the colouring for an
arbitrary frozen ambient triple. -/
theorem attach_same_stripe_source1352
    (Ui : Submodule k H) (P : H →ₗ[k] (I → k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hdim : finrank k Ui = finrank k (F⊕E→k))
    (a : R ↪ F) (l₀ : F) (h₀ : l₀∉Set.range a)
    (B' : Submodule k (I→k))
    (hquot : finrank k ((I→k) ⧸ B') ≤ finrank k (Option R→k))
    (W N : Submodule k (F⊕E→k)) (dNext dOut : ℕ)
    (hW : finrank k W≤dNext) (hN : finrank k N≤dOut)
    (hNext : finrank k Ui + (dNext-finrank k W) ≤ finrank k H)
    (hOut : finrank k Ui + (dOut-finrank k N) ≤ finrank k H) :
    ∃ (Ψ : (F⊕E→k) ≃ₗ[k] Ui) (Next Out : Submodule k H)
      (L : (Option R→k) →ₗ[k] ((I→k) ⧸ B')),
      let X := Ui.subtype.comp Ψ.toLinearMap
      let Y := fun l => P (X (Pi.basisFun k (F⊕E) l))
      Function.Surjective L ∧
      (∀ f, B'.mkQ (Y (.inl f))=L (massStripeY1352 a f)) ∧
      finrank k Next=dNext ∧ finrank k Out=dOut ∧
      (Next.mkQ.comp X).ker=W ∧ (Out.mkQ.comp X).ker=N := by
  classical
  let aa : R ↪ F⊕E := a.trans ⟨Sum.inl, Sum.inl_injective⟩
  have hbase : Sum.inl l₀ ∉ Set.range aa := by
    rintro ⟨r,hr⟩
    exact h₀ ⟨r,Sum.inl.inj hr⟩
  have hsize : finrank k (I→k) ≤ finrank k (F⊕E→k) := by
    rw [← hdim]
    exact LinearMap.finrank_le_finrank_of_surjective hP
  obtain ⟨Ylin,hY,L,hL,hColour⟩ := mass_stripe_quotient_lift1352 aa (.inl l₀) hbase B' hsize hquot
  obtain ⟨Ψ,Next,Out,hΨ,hNd,hOd,_,_,hNk,hOk⟩ :=
    same_actual_Y_and_owner_intersections_0245 Ui P Ylin W N dNext dOut
      hY hP hdim hW hN hNext hOut
  refine ⟨Ψ,Next,Out,L,hL,?_,hNd,hOd,hNk,hOk⟩
  intro f
  change B'.mkQ (((P.comp Ui.subtype).comp Ψ.toLinearMap) (Pi.basisFun k (F⊕E) (.inl f))) = _
  rw [show (P.comp Ui.subtype).comp Ψ.toLinearMap = Ylin from hΨ,hColour]
  congr 1
  classical
  unfold massStripeY1352
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp [aa]

#print axioms attach_same_stripe_source1352
end RectangularH3.X2
