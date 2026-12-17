import EarlyPaidTargetInjective95
import EarlyPaidTargetReorder96
import EarlyReceiverModulo55

namespace RectangularH3.EarlyTransport46

/-- In the original receiver labels the consecutive paid packet visits
distinct physical third-axis slots as soon as its size fits in the lane. -/
theorem actual_paid_packet_modulo96 {n a : ℕ}
    (p : Fin n ↪ Fin a) (Q Qr E : Fin a → ℕ)
    (e : ℕ → ℤ) (P : ℕ) (he : ∀ k, 0 ≤ e k) (h₀ : e 0 = 0)
    (hQ : ∀ g, (targetPaid92 p Q e P g).toNat + Qr g = Q g)
    (r : PhysicalPaidEdge93 p)
    (hE : 0 < E (paidEdgeDst93 p r))
    (hfit : paidEdgeCost93 Q e P r ≤ E (paidEdgeDst93 p r)) :
    Function.Injective (fun j : Fin (paidEdgeCost93 Q e P r) =>
      receiverSlot hE (targetPrefix96 hQ (paidTargetInterval95 p Q e P he h₀ ⟨r,j⟩)).2) := by
  exact packetModulo_injective hE hfit (paidTargetStart95 e r)

#print axioms actual_paid_packet_modulo96
end RectangularH3.EarlyTransport46
