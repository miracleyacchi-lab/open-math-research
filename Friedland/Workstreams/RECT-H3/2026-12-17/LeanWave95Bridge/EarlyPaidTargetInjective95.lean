import EarlyPaidTargetInterval95

namespace RectangularH3.EarlyTransport46

/-- The actual receiver paid interval address, in original receiver order. -/
def paidTargetInterval95 {n a : Nat} (p : Fin n ↪ Fin a) (Q : Fin a → Nat)
    (e : Nat → ℤ) (P : Nat) (he : ∀ k, 0 ≤ e k) (h₀ : e 0 = 0)
    (u : Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t)) :
    Σ g, Fin (targetPaid92 p Q e P g).toNat :=
  ⟨paidEdgeDst93 p u.1, ⟨paidTargetStart95 e u.1 + u.2.val,
    paidTargetInterval_inside95 p Q e P he h₀ u⟩⟩

/-- Distinct paid units receive distinct slots even with the stronger
consecutive-within-packet placement. -/
theorem paidTargetInterval_injective95 {n a : Nat} (p : Fin n ↪ Fin a) (Q : Fin a → Nat)
    (e : Nat → ℤ) (P : Nat) (he : ∀ k, 0 ≤ e k) (h₀ : e 0 = 0) :
    Function.Injective (paidTargetInterval95 p Q e P he h₀) := by
  let pred : Fin n → Fin n := fun i => ⟨i.val-1,by have h := i.isLt; omega⟩
  have hpos (i : Fin n) (k : Fin (e (2*i.val)).toNat) : 0<i.val := by
    by_contra! h
    have hz : i.val=0 := by omega
    simpa [hz,h₀] using k.isLt
  intro x y h
  have ht : paidEdgeDst93 p x.1 = paidEdgeDst93 p y.1 := congrArg Sigma.fst h
  have hv : paidTargetStart95 e x.1+x.2.val = paidTargetStart95 e y.1+y.2.val :=
    congrArg (fun z => z.2.val) h
  rcases x with ⟨⟨i,b⟩ | l,k⟩ <;> rcases y with ⟨⟨j,c⟩ | m,r⟩
  · cases b <;> cases c
    · change p (pred i) = p (pred j) at ht
      have hi := hpos i k
      have hj := hpos j r
      have hp := congrArg Fin.val (p.injective ht)
      dsimp [pred] at hp
      have hij : i=j := Fin.ext (by omega)
      subst j
      apply congrArg (Sigma.mk (Sum.inl (i,false) : PhysicalPaidEdge93 p))
      apply Fin.ext
      change (e (2*(i.val-1)+1)).toNat+k.val = (e (2*(i.val-1)+1)).toNat+r.val at hv
      omega
    · change p (pred i) = p j at ht
      have ht' := congrArg Fin.val (p.injective ht)
      dsimp [pred] at ht'
      change (e (2*(i.val-1)+1)).toNat+k.val = 0+r.val at hv
      have hr : r.val < (e (2*j.val+1)).toNat := r.isLt
      rw [ht'] at hv
      omega
    · change p i = p (pred j) at ht
      have ht' := congrArg Fin.val (p.injective ht)
      dsimp [pred] at ht'
      change 0+k.val = (e (2*(j.val-1)+1)).toNat+r.val at hv
      have hk : k.val < (e (2*i.val+1)).toNat := k.isLt
      rw [←ht'] at hv
      omega
    · change p i = p j at ht
      have hij := p.injective ht
      subst j
      apply congrArg (Sigma.mk (Sum.inl (i,true) : PhysicalPaidEdge93 p))
      exact Fin.ext (Nat.add_left_cancel hv)
  · cases b
    · exact (m.property ⟨pred i,ht⟩).elim
    · exact (m.property ⟨i,ht⟩).elim
  · cases c
    · exact (l.property ⟨pred j,ht.symm⟩).elim
    · exact (l.property ⟨j,ht.symm⟩).elim
  · change l.val=m.val at ht
    have hlm : l=m := Subtype.ext ht
    subst m
    apply congrArg (Sigma.mk (Sum.inr l : PhysicalPaidEdge93 p))
    exact Fin.ext (Nat.add_left_cancel hv)

#print axioms paidTargetInterval_injective95
end RectangularH3.EarlyTransport46
