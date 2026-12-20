import OuterNearReceiverAxes
import OuterNearPhysicalProbe

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] {M B K C J : ℕ}

/-- One receiver's standing products and exterior ordinary products, before
quotienting. The second kind is confined to the actual third axes designated
for owned/full incoming marks. -/
def nearReceiverProductRows (p : Fin (B-K) ↪ Fin B) (ζ : Fin J ↪ Fin C) :
    Matrix ((Fin (B-K) × Fin C) ⊕ (Fin B × Fin J)) (Fin B × Fin C) ℂ :=
  nearPairRows (Sum.elim (fun q => axis (p q.1)) (fun q => axis q.1))
    (Sum.elim (fun q => axis q.2) (fun q => axis (ζ q.2)))

/-- The receiver block comes with genuine owner annihilation, not a
presumed left-inverse. The source probe and owner axes are selected on the
same ambient middle coordinates. -/
theorem near_receiver_product_rows
    (e : NearSites I W ↪ Fin M) (β : Fin M ↪ Fin B)
    (h : (Fintype.card W+1)*Fintype.card I ≤ K)
    (ζ : Fin J ↪ Fin C) (k : Fin C) (hζ : ∀ j, ζ j ≠ k) :
    ∃ p : Fin (B-K) ↪ Fin B,
      nearReceiverProductRows p ζ *
        nearPhysicalProbe (literalProbe e β) (nearThirdProbe k)=0 := by
  obtain ⟨p,hp⟩ := near_receiver_standing_axes e β h
  refine ⟨p,?_⟩
  unfold nearReceiverProductRows
  apply near_probe_annihilates
  rintro (⟨j,l⟩ | ⟨j,l⟩)
  · exact Or.inl (hp j)
  · exact Or.inr (near_third_probe_other (hζ l))

#print axioms near_receiver_product_rows
end
end RectangularH3.PaperOuter44.Receiver
