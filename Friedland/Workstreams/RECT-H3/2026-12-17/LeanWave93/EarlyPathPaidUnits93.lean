import EarlyPaidResidualJoin93

namespace RectangularH3.EarlyTransport46
open EarlyResidue47
open scoped BigOperators

abbrev PhysicalPaidEdge93 {n a : Nat} (p : Fin n ↪ Fin a) :=
  (Fin n × Bool) ⊕ {g : Fin a // g ∉ Set.range p}

def paidEdgeSrc93 {n a : Nat} {p : Fin n ↪ Fin a}
    (leaves : {g : Fin a // g ∉ Set.range p} ↪ Fin n × Fin (leafCap n a)) :
    PhysicalPaidEdge93 p → Fin n :=
  Sum.elim Prod.fst (fun g => (leaves g).1)

def paidEdgeDst93 {n a : Nat} (p : Fin n ↪ Fin a) :
    PhysicalPaidEdge93 p → Fin a :=
  Sum.elim (fun x => if x.2 then p x.1 else p ⟨x.1.val-1,by have h := x.1.isLt; omega⟩) Subtype.val

def paidEdgeCost93 {n a : Nat} {p : Fin n ↪ Fin a}
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat) :
    PhysicalPaidEdge93 p → Nat :=
  Sum.elim (fun x => (if x.2 then e (2*x.1.val+1) else e (2*x.1.val)).toNat)
    (fun g => (charge P (Q g.val)).toNat)

/-- Each individual unit corresponds to a physical own, consecutive, or
leaf edge. The nonexistent left boundary cannot create any unit. -/
theorem actual_paid_unit_legal93 {n a : Nat} (own p : Fin n ↪ Fin a)
    (leaves : {g : Fin a // g ∉ Set.range p} ↪ Fin n × Fin (leafCap n a))
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat) (h₀ : e 0 = 0)
    (hown : ∀ i, cyclicAllowed own (fullSuccessor own) i (p i))
    (hnext : ∀ (i : Fin n) (hi : i.val+1<n),
      cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (p i))
    (hL : ∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val)
    (u : Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t)) :
    cyclicAllowed own (fullSuccessor own) (paidEdgeSrc93 leaves u.1) (paidEdgeDst93 p u.1) := by
  rcases u with ⟨⟨i,b⟩ | g,k⟩
  · cases b with
    | true => exact hown i
    | false =>
      have hk : k.val < (e (2*i.val)).toNat := k.isLt
      have hi : 0 < i.val := by
        by_contra! hz
        have h : i.val = 0 := by omega
        simp [h,h₀] at hk
      let j : Fin n := ⟨i.val-1,by omega⟩
      have hj : j.val+1<n := by
        dsimp [j]
        omega
      have he : (⟨j.val+1,hj⟩ : Fin n) = i := by
        apply Fin.ext
        dsimp [j]
        omega
      simpa only [he,paidEdgeSrc93,paidEdgeDst93,Sum.elim_inl,if_false,Bool.false_eq_true] using hnext j hj
  · exact hL g

theorem paid_unit_fibre_count93 {T A : Type*} [Fintype T] [DecidableEq A]
    (endpoint : T → A) (cost : T → Nat) (a : A) :
    Fintype.card {u : Σ t : T, Fin (cost t) // endpoint u.1 = a} =
      ∑ t : {t : T // endpoint t = a}, cost t.val := by
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun t => Fin (cost t))
    (fun t => endpoint t = a)), Fintype.card_sigma]
  simp only [Fintype.card_fin]

#print axioms actual_paid_unit_legal93
#print axioms paid_unit_fibre_count93
end RectangularH3.EarlyTransport46
