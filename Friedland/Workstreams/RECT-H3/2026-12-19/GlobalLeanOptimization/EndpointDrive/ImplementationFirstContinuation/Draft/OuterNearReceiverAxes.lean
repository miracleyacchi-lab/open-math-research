import OuterNearCollisionSites
import Mathlib.Data.Fintype.CardEmbedding

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] {M B K C : ℕ}

/-- Build the actual receiver's B−K standing middle axes outside the
literal collision probe. Thus all of its standing product rows vanish
under the probe, irrespective of their third factor. -/
theorem near_receiver_standing_axes
    (e : NearSites I W ↪ Fin M) (β : Fin M ↪ Fin B)
    (h : (Fintype.card W+1)*Fintype.card I ≤ K) :
    ∃ p : Fin (B-K) ↪ Fin B, ∀ j, literalProbe e β (axis (p j))=0 := by
  classical
  let selected : CollisionIndex I W ↪ Fin B :=
    ⟨fun q => β (e (.inl q)),fun _ _ h => Sum.inl.inj (e.injective (β.injective h))⟩
  let S := Set.range selected
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (↥Sᶜ : Type) := Fintype.ofFinite _
  have hs : Fintype.card S = (Fintype.card W+1)*Fintype.card I := by
    have he := Fintype.card_congr (Equiv.ofInjective selected selected.injective)
    change Fintype.card (CollisionIndex I W) = Fintype.card S at he
    rw [← he]
    simp [CollisionIndex,Nat.add_mul,Nat.add_comm]
  have hc : Fintype.card (Fin (B-K)) ≤ Fintype.card (↥Sᶜ : Type) := by
    rw [Fintype.card_compl_set,Fintype.card_fin,hs,Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨⟨fun j => (u j).val,fun j k he => u.injective (Subtype.ext he)⟩,?_⟩
  intro j
  funext q
  have hn : (u j).val ≠ β (e (.inl q)) := by
    intro he
    exact (u j).property ⟨q,he.symm⟩
  change axis (u j).val (β (e (.inl q))) = _
  simp [axis,hn,Ne.symm hn]

/-- Literal third coordinate for this group. All owned or full incoming
third axes must be chosen outside this coordinate. -/
def nearThirdProbe (k : Fin C) : Coords C →ₗ[ℂ] ℂ where
  toFun z := z k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem near_third_probe_self (k : Fin C) : nearThirdProbe k (axis k)=1 := by
  simp [nearThirdProbe,axis]

theorem near_third_probe_other {k j : Fin C} (hjk : j≠k) :
    nearThirdProbe k (axis j)=0 := by
  simp [nearThirdProbe,axis,hjk,Ne.symm hjk]

#print axioms near_receiver_standing_axes
#print axioms near_third_probe_self
#print axioms near_third_probe_other
end
end RectangularH3.PaperOuter44.Receiver
