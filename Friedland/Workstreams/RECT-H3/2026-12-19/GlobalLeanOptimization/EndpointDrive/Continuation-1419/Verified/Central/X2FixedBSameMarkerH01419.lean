import X2AttachSameStripeSource1352
import X2SameMarkerPhysicalH0Saturation1352

namespace RectangularH3.X2
open Submodule Module LinearMap RectangularH3.X1
open scoped Classical

variable {k H F Q T C Q' S I J R : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [Fintype F] [Fintype Q] [Fintype T] [Fintype C] [Fintype I] [Fintype J] [Fintype R]
variable {WPi Wj WCj : Type*}


/-- Literal fixed-exceptional-bank comparison. This step changes no entry
of the exceptional donor or its basic-label roster. It builds the source
frame while retaining the original Ui and chosen receiver P. -/
theorem fixed_B_same_marker_H01419
    (Ui : Submodule k H) (P : H →ₗ[k] (I → k))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hdim : finrank k Ui = finrank k (F⊕(Q⊕T)→k))
    (D : LiteralDonor0134 k F (Q⊕T) I J) (D' : LiteralDonor0134 k C (Q'⊕S) I J)
    (wp : WPi → F → k)
    (v : Wj → C → k) (vc : WCj → C → k) (s₀ : k)
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r∉Set.range a)
    (l₀ : F) (h₀ : l₀∉Set.range a) (t : J ↪ F)
    (hs : Function.Injective (D.slope ∘ Sum.inl))
    (hv : ∀ f,D.speed (.inl f)=D.slope (.inl f))
    (hz : ∀ j,D.z (.inl (t j))=Pi.basisFun k J j)
    (E : Finset C)
    (hquot : finrank k ((I→k) ⧸ Submodule.span k
      (Set.range (fun c : E => D'.y (.inl c.val)))) ≤ finrank k (Option R→k))
    (W N : Submodule k (F⊕(Q⊕T)→k))
    (hWMass : W = Submodule.span k (Set.range (fun r : R =>
      Sum.elim (massStripeW1352 a b r) (fun _ : Q⊕T => (0 : k))))) (dNext dOut : ℕ)
    (hW : finrank k W≤dNext) (hN : finrank k N≤dOut)
    (hNext : finrank k Ui + (dNext-finrank k W) ≤ finrank k H)
    (hOut : finrank k Ui + (dOut-finrank k N) ≤ finrank k H) :
    ∃ (Ψ : (F⊕(Q⊕T)→k) ≃ₗ[k] Ui) (Next Out : Submodule k H),
      let X := Ui.subtype.comp Ψ.toLinearMap
      let Y := fun l => P (X (Pi.basisFun k (F⊕(Q⊕T)) l))
      let A := { D with y := Y }
      (Next.mkQ.comp X).ker=W ∧ (Out.mkQ.comp X).ker=N ∧
      Submodule.span k (Set.range (literalCoreColumn0134 A D' (massStripeW1352 a b) wp s₀ v vc)) ⊔
        E.sup (fun c : C => (freeThirdColumn0134 (J:=J) (D'.y (.inl c))).range) = ⊤ := by
  classical
  let y := fun c : C => D'.y (.inl c)
  let B' := Submodule.span k (Set.range (fun c : E => y c.val))
  subst W
  obtain ⟨Ψ,Next,Out,L,hL,hCol,_,_,hNk,hOk⟩ :=
    attach_same_stripe_source1352 Ui P hP hdim a l₀ h₀ B' hquot
      _ N dNext dOut hW hN hNext hOut
  let X := Ui.subtype.comp Ψ.toLinearMap
  let A := { D with y := fun l => P (X (Pi.basisFun k (F⊕(Q⊕T)) l)) }
  refine ⟨Ψ,Next,Out,hNk,hOk,?_⟩
  exact same_marker_physical_H0_saturation1352 A D' (massStripeW1352 a b) wp s₀ v vc y E
    a b hb t hs hv hz (fun r => Submodule.subset_span ⟨r,rfl⟩) L hL hCol

#print axioms fixed_B_same_marker_H01419
end RectangularH3.X2
