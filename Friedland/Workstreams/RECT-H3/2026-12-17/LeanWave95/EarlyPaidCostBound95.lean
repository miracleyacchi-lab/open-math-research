import EarlyPaidTargetFibre93

namespace RectangularH3.EarlyTransport46
open EarlyResidue47

/-- Every nonempty paid-tree packet has an admissible size, in original
labels. A cost-zero boundary edge is not a packet. -/
theorem actual_paid_packet_size95 {n a : Nat} {p : Fin n ↪ Fin a}
    (Q : Fin a → Nat) (e : Nat → ℤ) {P : Nat} (hP : 0 < P)
    (he : ∀ k, e k = 0 ∨ ((P : ℤ) ≤ e k ∧ e k ≤ 2*(P : ℤ)-1))
    (t : PhysicalPaidEdge93 p) :
    paidEdgeCost93 Q e P t = 0 ∨
      (P ≤ paidEdgeCost93 Q e P t ∧ paidEdgeCost93 Q e P t ≤ 2*P-1) := by
  have ht (z : ℤ) (hz : z = 0 ∨ ((P : ℤ) ≤ z ∧ z ≤ 2*(P : ℤ)-1)) :
      z.toNat = 0 ∨ (P ≤ z.toNat ∧ z.toNat ≤ 2*P-1) := by
    rcases hz with h|⟨h,h'⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨by omega, by omega⟩
  rcases t with ⟨i,b⟩ | g
  · cases b
    · exact ht _ (he (2*i.val))
    · exact ht _ (he (2*i.val+1))
  · have hPi : (0 : ℤ) < (P : ℤ) := by omega
    exact ht _ (charge_range hPi (Q g.val))

#print axioms actual_paid_packet_size95
end RectangularH3.EarlyTransport46
