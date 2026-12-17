import EarlyPaidHall92

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

noncomputable def senderPaid92 {n a : Nat} (paired : Fin n ↪ Fin a)
    (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat) (i : Fin n) : ℤ := by
  classical
  letI : DecidablePred (fun j : Fin a => j∈Set.range paired) := Classical.decPred _
  exact leafDebit (fun g => (leaves g).1) (fun g => charge P (Q g.val)) i +
    (e (2*i.val)+e (2*i.val+1))

noncomputable def targetPaid92 {n a : Nat} (paired : Fin n ↪ Fin a)
    (Q : Fin a → Nat) (e : Nat → ℤ) (P : Nat) : Fin a → ℤ :=
  receiverPaid92 paired (fun i : Fin n => e (2*i.val+1)+e (2*i.val+2))
    (fun g => charge P (Q g.val))

set_option linter.style.haveILetI false in
/-- THIRD_GAP transport §2, through the actual residue allocation.
The initial charges and the residual Hall labels refer to the same
physical edges and each original source has reserved its charged prefix. -/
theorem physical_transport_residual92 {n a P : Nat}
    (hn : 4≤n) (ha : 8≤a) (hna : n≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S : Fin n → Nat) (Q : Fin a → Nat) (s q : Nat)
    (hS : ∀ i, S i≤s) (hQ : ∀ g, Q g≤q)
    (balance : (∑ i, S i)=∑ g, Q g)
    (hminS : ∀ i, ((a-1)/n+2)*(2*P-1)≤S i)
    (hminQ : ∀ g, 2*(2*P-1)≤Q g)
    (h₁ : (a+n-1)*(2*P-1)+(s+2*q)≤∑ g, Q g)
    (h₂ : (a+n-1)*(2*P-1)+(2*s+q)≤∑ g, Q g) :
    ∃ (paired : Fin n ↪ Fin a)
      (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
      (e : Nat → ℤ),
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) ∧
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) ∧
      (∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val) ∧
      e 0=0 ∧ e (2*n)=0 ∧
      (∀ k, e k=0 ∨ ((P : ℤ)≤e k ∧ e k≤2*(P : ℤ)-1)) ∧
      ∃ f : (Σ g, Fin (((Q g : ℤ)-targetPaid92 paired Q e P g).toNat)) ↪
        (Σ i, Fin (S i)), ∀ t,
        cyclicAllowed own (fullSuccessor own) (f t).1 t.1 ∧
        (senderPaid92 paired leaves Q e P (f t).1).toNat ≤ (f t).2.val := by
  classical
  have hPh : 0 < (P : ℤ) := by omega
  have hcast : ((2*P-1 : Nat) : ℤ)=2*(P : ℤ)-1 := by omega
  have hb : (∑ i, (S i : ℤ))=∑ g, (Q g : ℤ) := by exact_mod_cast balance
  have hmS (i) : ((((a-1)/n : Nat) : ℤ)+2)*(2*(P : ℤ)-1)≤S i := by
    rw [← hcast]
    exact_mod_cast hminS i
  have hmQ (g) : 2*(2*(P : ℤ)-1)≤Q g := by
    rw [← hcast]
    exact_mod_cast hminQ g
  obtain ⟨paired,leaves,e,hown,hnext,hL,h0,hend,hc,hrS,hrV,hrL,hpaid⟩ :=
    physical_paid_path_exact91 hn ha hna own (fun i => (S i : ℤ)) (fun g => (Q g : ℤ))
      hPh hb hmS hmQ
  letI : DecidablePred (fun j : Fin a => j∈Set.range paired) := Classical.decPred _
  let leaf := fun g : {j : Fin a // j ∉ Set.range paired} => charge P (Q g.val)
  let v := fun i : Fin n => e (2*i.val+1)+e (2*i.val+2)
  let U := senderPaid92 paired leaves Q e P
  let V := targetPaid92 paired Q e P
  have hVpaired (i : Fin n) : V (paired i) = v i := receiver_paid_paired92 paired v leaf i
  have hVleaf (g : {j : Fin a // j ∉ Set.range paired}) : V g.val = leaf g :=
    receiver_paid_leaf92 paired v leaf g
  have hVtotal : (∑ i, v i) + (∑ g, leaf g) = ∑ g, V g :=
    receiver_paid_total92 paired v leaf
  have hpaid' : (∑ i, U i) = ∑ g, V g := hpaid.trans hVtotal
  have hel (k) : 0≤e k := by
    rcases hc k with h|h <;> omega
  have hleaf (g : {j : Fin a // j ∉ Set.range paired}) : 0≤leaf g := by
    have h := charge_range hPh (Q g.val)
    change 0≤charge P (Q g.val)
    rcases h with h|h <;> omega
  have hUp (i) : 0≤U i := by
    change 0 ≤ leafDebit (fun g => (leaves g).1) leaf i + (e (2*i.val)+e (2*i.val+1))
    have hd : 0 ≤ leafDebit (fun g => (leaves g).1) leaf i := by
      unfold leafDebit
      apply Finset.sum_nonneg
      intro g hg
      split
      · exact hleaf g
      · omega
    exact add_nonneg hd (add_nonneg (hel _) (hel _))
  have hVp (g) : 0≤V g := by
    by_cases h : g∈Set.range paired
    · obtain ⟨i,rfl⟩ := h
      rw [hVpaired]
      exact add_nonneg (hel _) (hel _)
    · let w : {j : Fin a // j∉Set.range paired} := ⟨g,h⟩
      have hw := hVleaf w
      change V g = leaf w at hw
      rw [hw]
      exact hleaf w
  have hrQ (g) : 0≤(Q g : ℤ)-V g ∧ (P : ℤ)∣(Q g : ℤ)-V g := by
    by_cases h : g∈Set.range paired
    · obtain ⟨i,rfl⟩ := h
      rw [hVpaired]
      exact hrV i
    · let w : {j : Fin a // j∉Set.range paired} := ⟨g,h⟩
      have hw := hVleaf w
      change V g = leaf w at hw
      rw [hw]
      exact hrL w
  have hcost : (∑ g, V g)≤(((a+n-1)*(2*P-1) : Nat) : ℤ) := by
    rw [← hpaid', Nat.cast_mul, hcast]
    exact physical_paid_cap91 (by omega) hna paired leaves (fun g => Q g) e hPh h0 hc
  refine ⟨paired,leaves,e,hown,hnext,hL,h0,hend,hc,?_⟩
  exact physical_equal_caps_int92 (by omega) hP own S Q U V s q ((a+n-1)*(2*P-1))
    hS hQ balance hUp hVp hrS hrQ hpaid' hcost h₁ h₂

#print axioms physical_transport_residual92
end RectangularH3.EarlyTransport46
