import EarlyPaidSourceFibre93

namespace RectangularH3.EarlyTransport46
open EarlyResidue47
open scoped BigOperators

/-- The receiving endpoint of a paid path unit has exactly its paid
prefix-size multiplicity; leaves count their own cost once. -/
theorem actual_paid_target_fibre93 {n a : Nat} (p : Fin n ↪ Fin a)
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat)
    (he : ∀ k, 0 ≤ e k) (h₀ : e 0 = 0) (hend : e (2*n) = 0)
    (g : Fin a) :
    Fintype.card {u : Σ t : PhysicalPaidEdge93 p, Fin (paidEdgeCost93 Q e P t) //
      paidEdgeDst93 p u.1 = g} = (targetPaid92 p Q e P g).toNat := by
  classical
  rw [paid_unit_fibre_sum93, Fintype.sum_sum_type, Fintype.sum_prod_type]
  let pred : Fin n → Fin n := fun i => ⟨i.val-1,by have h := i.isLt; omega⟩
  have hm : ((∑ i : Fin n, ∑ b : Bool,
        if paidEdgeDst93 p (Sum.inl (i,b)) = g then paidEdgeCost93 (p := p) Q e P (Sum.inl (i,b)) else 0) : Nat) =
      (∑ i : Fin n, if p (pred i) = g then (e (2*i.val)).toNat else 0) +
      ∑ i : Fin n, if p i = g then (e (2*i.val+1)).toNat else 0 := by
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (if p j = g then (e (2*j.val+1)).toNat else 0) +
        (if p (pred j) = g then (e (2*j.val)).toNat else 0) = _
    exact Nat.add_comm _ _
  rw [hm]
  change ((∑ i : Fin n, if p (pred i) = g then (e (2*i.val)).toNat else 0) +
      ∑ i : Fin n, if p i = g then (e (2*i.val+1)).toNat else 0) +
      (∑ l : {l : Fin a // l ∉ Set.range p},
        if l.val = g then (charge P (Q l.val)).toNat else 0) = _
  by_cases hg : g ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hg
    have own : (∑ j : Fin n, if p j = p i then (e (2*j.val+1)).toNat else 0) =
        (e (2*i.val+1)).toNat := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact if_neg (fun h => hji (p.injective h))
      · simp
    have leaf : (∑ l : {l : Fin a // l ∉ Set.range p},
        if l.val = p i then (charge P (Q l.val)).toNat else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact if_neg (fun hh => l.property ⟨i,hh.symm⟩)
    have prev : (∑ j : Fin n, if p (pred j) = p i then (e (2*j.val)).toNat else 0) =
        (e (2*i.val+2)).toNat := by
      by_cases hi : i.val+1<n
      · let j₀ : Fin n := ⟨i.val+1,hi⟩
        rw [Finset.sum_eq_single j₀]
        · have hpred : pred j₀ = i := by apply Fin.ext; dsimp [pred,j₀]
          simp [hpred,j₀,show 2*(i.val+1)=2*i.val+2 by omega]
        · intro j _ hj
          by_cases hjz : j.val=0
          · simp [hjz,h₀]
          · have hdiff : p (pred j) ≠ p i := by
              intro hh
              have he' := congrArg Fin.val (p.injective hh)
              dsimp [pred] at he'
              apply hj
              apply Fin.ext
              dsimp [j₀]
              omega
            simp [hdiff]
        · simp
      · have hi' : 2*i.val+2=2*n := by have hh := i.isLt; omega
        rw [hi',hend]
        change _ = 0
        apply Finset.sum_eq_zero
        intro j _
        by_cases hjz : j.val=0
        · simp [hjz,h₀]
        · have hdiff : p (pred j) ≠ p i := by
            intro hh
            have he' := congrArg Fin.val (p.injective hh)
            have hj := j.isLt
            dsimp [pred] at he'
            omega
          simp [hdiff]
    unfold targetPaid92
    rw [prev,own,leaf,add_zero,receiver_paid_paired92,Int.toNat_add (he _) (he _)]
    exact Nat.add_comm _ _
  · have noPrev : (∑ j : Fin n, if p (pred j) = g then (e (2*j.val)).toNat else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun h => hg ⟨pred j,h⟩)
    have noOwn : (∑ j : Fin n, if p j = g then (e (2*j.val+1)).toNat else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun h => hg ⟨j,h⟩)
    rw [noPrev,noOwn,zero_add,zero_add]
    let l₀ : {l : Fin a // l ∉ Set.range p} := ⟨g,hg⟩
    rw [Finset.sum_eq_single l₀]
    · have hleaf := receiver_paid_leaf92 p
        (fun i : Fin n => e (2*i.val+1)+e (2*i.val+2)) (fun l => charge P (Q l.val)) l₀
      unfold targetPaid92
      rw [show g=l₀.val from rfl,hleaf]
      simp
    · intro l _ hl
      exact if_neg (fun h => hl (Subtype.ext h))
    · simp

#print axioms actual_paid_target_fibre93
end RectangularH3.EarlyTransport46
