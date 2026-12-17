import EarlyPathPaidUnits93

namespace RectangularH3.EarlyTransport46
open EarlyResidue47
open scoped BigOperators

theorem paid_unit_fibre_sum93 {T A : Type*} [Fintype T] [DecidableEq A]
    (endpoint : T → A) (cost : T → Nat) (a : A) :
    Fintype.card {u : Σ t : T, Fin (cost t) // endpoint u.1 = a} =
      ∑ t, if endpoint t = a then cost t else 0 := by
  rw [paid_unit_fibre_count93, ←Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) cost).symm

set_option maxHeartbeats 600000 in
/-- Source multiplicities agree with the actual charged prefixes of the
path: the two incident path charges and the legal leaf-debit total. -/
theorem actual_paid_source_fibre93 {n a : Nat} (p : Fin n ↪ Fin a)
    (leaves : {g : Fin a // g ∉ Set.range p} ↪ Fin n × Fin (leafCap n a))
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat)
    (he : ∀ k, 0 ≤ e k)
    (hL : ∀ g : {g : Fin a // g ∉ Set.range p}, 0 ≤ charge P (Q g.val))
    (i : Fin n) :
    Fintype.card {u : Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t) //
      paidEdgeSrc93 leaves u.1 = i} = (senderPaid92 p leaves Q e P i).toNat := by
  classical
  rw [paid_unit_fibre_sum93, Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp only [paidEdgeSrc93, paidEdgeCost93, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single i]
  · simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    have hsum : (∑ (g : {g : Fin a // g ∉ Set.range p}),
        if (leaves g).1 = i then (charge P (Q g.val)).toNat else 0 : Nat) =
        (leafDebit (fun g => (leaves g).1) (fun g => charge P (Q g.val)) i).toNat := by
      have aux (g : {g : Fin a // g ∉ Set.range p}) :
          ((if (leaves g).1 = i then (charge P (Q g.val)).toNat else 0 : Nat) : ℤ) =
          if (leaves g).1 = i then charge P (Q g.val) else 0 := by
        by_cases hh : (leaves g).1 = i <;> simp [hh, Int.toNat_of_nonneg (hL g)]
      apply Int.ofNat_inj.mp
      rw [Nat.cast_sum]
      simp only [aux]
      rw [Int.toNat_of_nonneg]
      · simp only [leafDebit]
      · unfold leafDebit
        exact Finset.sum_nonneg (fun g _ => by split; exact hL g; exact le_rfl)
    have hdebit : 0 ≤ leafDebit (fun g => (leaves g).1)
        (fun g => charge P (Q g.val)) i := by
      unfold leafDebit
      exact Finset.sum_nonneg (fun g _ => by split; exact hL g; exact le_rfl)
    change (e (2*i.val+1)).toNat + (e (2*i.val)).toNat +
      (∑ (g : {g : Fin a // g ∉ Set.range p}),
        if (leaves g).1 = i then (charge P (Q g.val)).toNat else 0 : Nat) = _
    rw [hsum]
    let FN : Fintype {g : Fin a // g ∉ Set.range p} := inferInstance
    let FC : Fintype {g : Fin a // g ∉ Set.range p} :=
      @Subtype.fintype _ _ (fun j =>
        @instDecidableNot _ (Classical.decPred (fun k : Fin a => k∈Set.range p) j)) _
    have hFC : @leafDebit _ _ FC (fun g => (leaves g).1)
        (fun g => charge P (Q g.val)) i =
        @leafDebit _ _ FN (fun g => (leaves g).1) (fun g => charge P (Q g.val)) i :=
      congrArg (fun I => @leafDebit _ _ I (fun g => (leaves g).1)
        (fun g => charge P (Q g.val)) i) (Subsingleton.elim FC FN)
    have hc : 0 ≤ @leafDebit _ _ FC (fun g => (leaves g).1)
        (fun g => charge P (Q g.val)) i :=
      (congrArg (fun z : ℤ => 0 ≤ z) hFC).mpr hdebit
    have hright : (senderPaid92 p leaves Q e P i).toNat =
        (@leafDebit _ _ FC (fun g => (leaves g).1)
          (fun g => charge P (Q g.val)) i).toNat +
        ((e (2*i.val)) + (e (2*i.val+1))).toNat := by
      unfold senderPaid92
      change ((@leafDebit _ _ FC (fun g => (leaves g).1) (fun g => charge P (Q g.val)) i) +
          (e (2*i.val)+e (2*i.val+1))).toNat = _
      exact Int.toNat_add hc (add_nonneg (he (2*i.val)) (he (2*i.val+1)))
    refine Eq.trans ?_ ((congrArg (fun z : ℤ => z.toNat +
      (e (2*i.val)+e (2*i.val+1)).toNat) hFC).symm.trans hright.symm)
    rw [Int.toNat_add (he (2*i.val)) (he (2*i.val+1))]
    ac_rfl
  · intro j _ hji
    simp [hji]
  · simp

#print axioms actual_paid_source_fibre93
end RectangularH3.EarlyTransport46
