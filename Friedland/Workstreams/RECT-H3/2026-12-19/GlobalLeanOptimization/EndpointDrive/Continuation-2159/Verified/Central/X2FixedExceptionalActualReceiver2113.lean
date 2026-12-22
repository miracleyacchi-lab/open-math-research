import X2AugmentedLeadingFixedY2113
import X2SameYOwnerIntersection0245
import X2SelectProjectedOutgoing2113

namespace RectangularH3.X2
open Submodule Module LinearMap RectangularH3.X1
open scoped Classical

variable {k H F Q T C Q' S I J R WPi Wj WCj : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [Fintype F] [Fintype Q] [Fintype T] [Fintype C] [Fintype I] [Fintype J] [Fintype R]

/-- Actual augmented H₀ for a fixed exceptional donor. Choose its
saturation Y first, then construct one primary lift and its physical
Next/Out. Out also spans with the true receiver Ug (it is g.Next);
neither the saturated Y nor any exceptional donor column is replaced. -/
theorem x2_fixed_exceptional_actual_receiver2113
    (Ui Ug : Submodule k H) (P : H →ₗ[k] (I→k))
    (hK : P.ker = Ug) (hP : Function.Surjective (P.comp Ui.subtype))
    (hdim : finrank k Ui = finrank k (F⊕(Q⊕T)→k))
    (D : LiteralDonor0134 k F (Q⊕T) I J) (D' : LiteralDonor0134 k C (Q'⊕S) I J)
    (wp : WPi → F → k) (v : Wj → C → k) (vc : WCj → C → k) (s₀ : k)
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r∉Set.range a)
    (l₀ : F) (h₀ : l₀∉Set.range a) (t : J ↪ F)
    (hs : Function.Injective (D.slope ∘ Sum.inl))
    (hv : ∀ f,D.speed (.inl f)=D.slope (.inl f))
    (hz : ∀ j,D.z (.inl (t j))=Pi.basisFun k J j)
    (s : Finset C)
    (hquot : finrank k ((I→k) ⧸ Submodule.span k
      (Set.range (fun l : s => D'.y (.inl l.val)))) ≤ finrank k (Option R→k))
    (W₀ Wstar S₀ N₀ : Submodule k (F⊕(Q⊕T)→k))
    (m dNext : ℕ)
    (hN₀ : finrank k N₀=m) (hSN : S₀≤N₀) (hN0 : N₀⊓W₀=⊥) (hNS : N₀⊓Wstar=S₀)
    (h0L : finrank k W₀ + m ≤ finrank k (F⊕(Q⊕T)→k))
    (hstarL : finrank k Wstar + m ≤ finrank k (F⊕(Q⊕T)→k))
    (hDiff : finrank k Ui ≤ finrank k Ug + 1)
    (hPos : finrank k Ug < finrank k Ui → finrank k S₀ < m ∧ finrank k S₀ < finrank k (I→k)) :
    let W := Submodule.span k (Set.range (fun r : R =>
      Sum.elim (massStripeW1352 a b r) (fun _ : Q⊕T => (0:k))))
    Disjoint N₀ W →
    finrank k W + m ≤ finrank k (F⊕(Q⊕T)→k) →
    finrank k W ≤ dNext →
    finrank k Ui + (dNext-finrank k W) ≤ finrank k H →
    ∃ (Ψ : (F⊕(Q⊕T)→k) ≃ₗ[k] Ui) (Next Out : Submodule k H)
      (N : Submodule k (F⊕(Q⊕T)→k)),
      let X := Ui.subtype.comp Ψ.toLinearMap
      let A := { D with y := fun l => P (X (Pi.basisFun k (F⊕(Q⊕T)) l)) }
      finrank k Next=dNext ∧ (Next.mkQ.comp X).ker=W ∧
      finrank k N=m ∧ S₀≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S₀ ∧
      finrank k Out=m+(finrank k H - finrank k Ui) ∧
      (Out.mkQ.comp X).ker=N ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ ∧
      Submodule.span k (Set.range (literalCoreColumn0134 A D' (massStripeW1352 a b) wp s₀ v vc)) ⊔
        s.sup (fun l => (freeThirdColumn0134 (J:=J) (D'.y (.inl l))).range) = ⊤ := by
  classical
  intro W hNW hWL hW hNext
  have hSize : finrank k (I→k) ≤ finrank k (F⊕(Q⊕T)→k) := by
    rw [← hdim]
    exact LinearMap.finrank_le_finrank_of_surjective hP
  obtain ⟨Y,hY,hSat⟩ :=
    x2_augmented_leading_fixed_Y2113 D D' wp v vc s₀ a b hb l₀ h₀ t hs hv hz s hSize hquot
  obtain ⟨Ψ,Next,_,hΨ,hNd,_,_,_,hNk,_⟩ :=
    same_actual_Y_and_owner_intersections_0245 Ui P Y W N₀ dNext m
      hY hP hdim hW (le_of_eq hN₀) hNext
      (by rw [hN₀,Nat.sub_self,add_zero]; exact Submodule.finrank_le Ui)
  let X := Ui.subtype.comp Ψ.toLinearMap
  have hX : Function.Injective X := Subtype.val_injective.comp Ψ.injective
  have hXRange : X.range = Ui := by
    change (Ui.subtype.comp Ψ.toLinearMap).range = Ui
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  obtain ⟨N,O,hN,hSN',hNW',hN0',hNS',hO,hOK,hUI,hUG⟩ :=
    x2_select_projected_outgoing2113 Ui Ug X hX hXRange P hK Y hΨ hY
      W W₀ Wstar S₀ N₀ m hN₀ hSN hNW hN0 hNS hWL h0L hstarL hDiff hPos
  refine ⟨Ψ,Next,O,N,hNd,hNk,hN,hSN',hNW',hN0',hNS',hO,hOK,hUI,hUG,?_⟩
  have hRead (l : F⊕(Q⊕T)) :
      P (X (Pi.basisFun k (F⊕(Q⊕T)) l)) = Y (Pi.basisFun k (F⊕(Q⊕T)) l) :=
    congrArg (fun L : (F⊕(Q⊕T)→k) →ₗ[k] (I→k) => L (Pi.basisFun k (F⊕(Q⊕T)) l)) hΨ
  have hEq : (fun l : F⊕(Q⊕T) => P (X (Pi.basisFun k (F⊕(Q⊕T)) l))) = (fun l => Y (Pi.basisFun k (F⊕(Q⊕T)) l)) := funext hRead
  change Submodule.span k (Set.range (literalCoreColumn0134 ({D with y := fun l => P (X (Pi.basisFun k (F⊕(Q⊕T)) l))} : LiteralDonor0134 k F (Q⊕T) I J) D' (massStripeW1352 a b) wp s₀ v vc)) ⊔ s.sup (fun l => (freeThirdColumn0134 (J:=J) (D'.y (.inl l))).range) = ⊤
  rw [hEq]
  exact hSat

#print axioms x2_fixed_exceptional_actual_receiver2113
end RectangularH3.X2
