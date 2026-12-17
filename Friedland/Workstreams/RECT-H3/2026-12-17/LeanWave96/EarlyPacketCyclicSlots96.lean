import EarlyPaidTargetInjective95
import EarlyReceiverJoin56

namespace RectangularH3.EarlyTransport46

theorem batchNumber_value96 {P q : ℕ} (d : P ∣ q) (k : Fin (q/P)) (i : Fin P) :
    (batchNumber d (k,i)).val = k.val*P+i.val := by
  change i.val + P*k.val = _
  ac_rfl

/-- The physical Hall suffix's receiver positions, before cyclic placement. -/
def residualReceiverPos96 {G : Type*} {P : ℕ}
    {V Qr Q : G → ℕ} (hq : ∀ g, V g + Qr g = Q g)
    (dq : ∀ g, P ∣ Qr g) (g : G) (k : Fin (Qr g/P)) (i : Fin P) : Fin (Q g) :=
  ⟨V g + (batchNumber (dq g) (k,i)).val, by
    rw [← hq g]
    exact Nat.add_lt_add_left (batchNumber (dq g) (k,i)).isLt _⟩

/-- Apply the slot schedule to the actual original units. A paid edge and
a residual Hall batch each have distinct slots internally. Distinct
packets may share a slot; the capacity counts precisely the original
labels in its fibre, via the original global route. -/
theorem actual_packet_cyclic_slots96 {n a P : ℕ} {I : Type*}
    (p : Fin n ↪ Fin a) (S : I → ℕ) (Q W : Fin a → ℕ) (e : ℕ → ℤ)
    (Wpos : ∀ g, 0 < W g) (hW : ∀ g, 2*P-1 ≤ W g) (hP : 0 < P)
    (hsize : ∀ t : PhysicalPaidEdge93 p, paidEdgeCost93 Q e P t ≤ 2*P-1)
    (paidPos : ∀ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t) →
      Fin (Q (paidEdgeDst93 p t)))
    (hpaid : ∀ t i, (paidPos t i).val = paidTargetStart95 e t + i.val)
    (Qr : Fin a → ℕ)
    (hq : ∀ g, (targetPaid92 p Q e P g).toNat + Qr g = Q g)
    (dq : ∀ g, P ∣ Qr g)
    (route : (Σ g, Fin (Q g)) ↪ (Σ i, Fin (S i))) :
    (∀ t : PhysicalPaidEdge93 p, Function.Injective
      (fun i => receiverSlot (Wpos (paidEdgeDst93 p t)) (paidPos t i))) ∧
    (∀ (g : Fin a) (k : Fin (Qr g/P)), Function.Injective
      (fun i => receiverSlot (Wpos g) (residualReceiverPos96 hq dq g k i))) ∧
    (∀ (g : Fin a) (z : Fin (W g)),
      ∃ f : {i : Fin (Q g) // receiverSlot (Wpos g) i=z} ↪ (Σ i, Fin (S i)),
        (∀ i, f i = route ⟨g,i.val⟩) ∧
        Fintype.card {i : Fin (Q g) // receiverSlot (Wpos g) i=z} ≤
          (Q g + W g - 1)/W g) := by
  refine ⟨?_,?_,?_⟩
  · intro t i j h
    have hm := congrArg Fin.val h
    change (paidPos t i).val % _ = (paidPos t j).val % _ at hm
    rw [hpaid,hpaid] at hm
    exact packetModulo_injective (Wpos _) ((hsize t).trans (hW _))
      (paidTargetStart95 e t) (Fin.ext hm)
  · intro g k i j h
    have hp : P ≤ W g := by have hh := hW g; omega
    have hm := congrArg Fin.val h
    change ((targetPaid92 p Q e P g).toNat + (batchNumber (dq g) (k,i)).val) % W g =
      ((targetPaid92 p Q e P g).toNat + (batchNumber (dq g) (k,j)).val) % W g at hm
    simp only [batchNumber_value96,← Nat.add_assoc] at hm
    exact packetModulo_injective (Wpos g) hp ((targetPaid92 p Q e P g).toNat+k.val*P)
      (Fin.ext hm)
  · intro g z
    exact ⟨physicalSlotLabels route g (Wpos g) z,fun _ => rfl, receiverSlot_card (Wpos g) z⟩

#print axioms actual_packet_cyclic_slots96
end RectangularH3.EarlyTransport46
