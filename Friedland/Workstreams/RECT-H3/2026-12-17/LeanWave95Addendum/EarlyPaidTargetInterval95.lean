import EarlyFullPaidPackets95

namespace RectangularH3.EarlyTransport46
open EarlyResidue47

/-- Paid packet starts in target-prefix coordinates: own and leaf packets
start at 0; a predecessor packet follows the own packet there. -/
def paidTargetStart95 {n a : Nat} {p : Fin n ↪ Fin a} (e : Nat → ℤ) :
    PhysicalPaidEdge93 p → Nat :=
  Sum.elim (fun x => if x.2 then 0 else (e (2*(x.1.val-1)+1)).toNat)
    (fun _ => 0)

/-- Each actual paid packet lies wholly inside its receiver prefix when
placed as a consecutive interval. -/
theorem paidTargetInterval_inside95 {n a : Nat} (p : Fin n ↪ Fin a) (Q : Fin a → Nat)
    (e : Nat → ℤ) (P : Nat) (he : ∀ k, 0 ≤ e k) (h₀ : e 0 = 0)
    (u : Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t)) :
    paidTargetStart95 (p := p) e u.1 + u.2.val <
      (targetPaid92 p Q e P (paidEdgeDst93 p u.1)).toNat := by
  rcases u with ⟨⟨i,b⟩ | g,k⟩
  · cases b
    · have hk : k.val < (e (2*i.val)).toNat := k.isLt
      have hi : 0 < i.val := by
        by_contra! hz
        have h : i.val = 0 := by omega
        simp [h,h₀] at hk
      let j : Fin n := ⟨i.val-1,by omega⟩
      change (e (2*j.val+1)).toNat+k.val < (targetPaid92 p Q e P (p j)).toNat
      unfold targetPaid92
      rw [receiver_paid_paired92,Int.toNat_add (he _) (he _)]
      have hj : 2*j.val+2=2*i.val := by dsimp [j]; omega
      rw [hj]
      omega
    · change 0+k.val < (targetPaid92 p Q e P (p i)).toNat
      unfold targetPaid92
      rw [receiver_paid_paired92,Int.toNat_add (he _) (he _)]
      have hk : k.val < (e (2*i.val+1)).toNat := k.isLt
      omega
  · change 0+k.val < (targetPaid92 p Q e P g.val).toNat
    unfold targetPaid92
    rw [receiver_paid_leaf92]
    exact (by simpa only [Nat.zero_add] using (show k.val < (charge P (Q g.val)).toNat from k.isLt))

#print axioms paidTargetInterval_inside95
end RectangularH3.EarlyTransport46
