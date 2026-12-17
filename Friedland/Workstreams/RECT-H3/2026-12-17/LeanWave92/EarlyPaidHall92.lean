import EarlyPaidPathExact91
import EarlyPaidCap91
import EarlyPhysicalHall67

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

/-- The receiver cost is the two adjacent path payments on a paired
receiver, and the leaf payment on exactly its actual complement. -/
noncomputable def receiverPaid92 {n a : Nat} (paired : Fin n ↪ Fin a)
    (v : Fin n → ℤ) (leaf : {g : Fin a // g∉Set.range paired} → ℤ) (g : Fin a) : ℤ := by
  classical
  exact if h : g∈Set.range paired then v ((Equiv.ofInjective paired paired.injective).symm ⟨g,h⟩)
    else leaf ⟨g,h⟩

@[simp] theorem receiver_paid_paired92 {n a : Nat} (paired : Fin n ↪ Fin a)
    (v : Fin n → ℤ) (leaf : {g : Fin a // g∉Set.range paired} → ℤ) (i : Fin n) :
    receiverPaid92 paired v leaf (paired i) = v i := by
  classical
  unfold receiverPaid92
  rw [dif_pos ⟨i,rfl⟩]
  exact congrArg v ((Equiv.ofInjective paired paired.injective).symm_apply_apply i)

@[simp] theorem receiver_paid_leaf92 {n a : Nat} (paired : Fin n ↪ Fin a)
    (v : Fin n → ℤ) (leaf : {g : Fin a // g∉Set.range paired} → ℤ)
    (g : {g : Fin a // g∉Set.range paired}) :
    receiverPaid92 paired v leaf g.val = leaf g := by
  classical
  unfold receiverPaid92
  rw [dif_neg g.property]

theorem receiver_paid_total92 {n a : Nat} (paired : Fin n ↪ Fin a)
    [DecidablePred (fun j : Fin a => j∈Set.range paired)]
    (v : Fin n → ℤ) (leaf : {g : Fin a // g∉Set.range paired} → ℤ) :
    (∑ i, v i)+(∑ g, leaf g) = ∑ g, receiverPaid92 paired v leaf g := by
  simpa only [receiver_paid_paired92,receiver_paid_leaf92] using
    sum_paired_and_leaves paired (receiverPaid92 paired v leaf)

/-- Hall on remaining actual slots, with its integer bookkeeping checked
before conversion to natural prefix lengths. -/
theorem physical_equal_caps_int92 {n a P : Nat} (ha : 3≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S : Fin n → Nat) (Q : Fin a → Nat)
    (U : Fin n → ℤ) (V : Fin a → ℤ) (s q B : Nat)
    (hS : ∀ i, S i≤s) (hQ : ∀ g, Q g≤q)
    (hsame : (∑ i, S i)=∑ g, Q g)
    (hU : ∀ i, 0≤U i) (hV : ∀ g, 0≤V g)
    (hrS : ∀ i, 0≤(S i : ℤ)-U i ∧ (P : ℤ)∣(S i : ℤ)-U i)
    (hrQ : ∀ g, 0≤(Q g : ℤ)-V g ∧ (P : ℤ)∣(Q g : ℤ)-V g)
    (hpay : (∑ i, U i)=∑ g, V g) (hb : (∑ g, V g)≤(B : ℤ))
    (h₁ : B+(s+2*q)≤∑ g, Q g) (h₂ : B+(2*s+q)≤∑ g, Q g) :
    ∃ f : (Σ g, Fin (((Q g : ℤ)-V g).toNat)) ↪ (Σ i, Fin (S i)), ∀ t,
      cyclicAllowed own (fullSuccessor own) (f t).1 t.1 ∧
      (U (f t).1).toNat ≤ (f t).2.val := by
  have hspl (i) : (U i).toNat + ((S i : ℤ)-U i).toNat=S i := by
    have h := hU i
    have hh := (hrS i).1
    omega
  have hqpl (g) : (V g).toNat + ((Q g : ℤ)-V g).toNat=Q g := by
    have h := hV g
    have hh := (hrQ g).1
    omega
  have huint (i) : (((U i).toNat : Nat) : ℤ)=U i := by
    have h := hU i
    omega
  have hvint (g) : (((V g).toNat : Nat) : ℤ)=V g := by
    have h := hV g
    omega
  have hpay' : (∑ i, (U i).toNat)=∑ g, (V g).toNat := by
    exact_mod_cast (show ((∑ i, (U i).toNat : Nat) : ℤ) = ((∑ g, (V g).toNat : Nat) : ℤ) by
      push_cast
      simp only [huint,hvint,hpay])
  have hb' : (∑ g, (V g).toNat)≤B := by
    exact_mod_cast (show ((∑ g, (V g).toNat : Nat) : ℤ) ≤ (B : ℤ) by
      push_cast
      simpa only [hvint] using hb)
  have ds (i) : P∣((S i : ℤ)-U i).toNat := by
    have he : ((((S i : ℤ)-U i).toNat : Nat) : ℤ) = (S i : ℤ)-U i := by
      have h := (hrS i).1
      omega
    exact_mod_cast (show (P : ℤ) ∣ ((((S i : ℤ)-U i).toNat : Nat) : ℤ) by rw [he]; exact (hrS i).2)
  have dq (g) : P∣((Q g : ℤ)-V g).toNat := by
    have he : ((((Q g : ℤ)-V g).toNat : Nat) : ℤ) = (Q g : ℤ)-V g := by
      have h := (hrQ g).1
      omega
    exact_mod_cast (show (P : ℤ) ∣ ((((Q g : ℤ)-V g).toNat : Nat) : ℤ) by rw [he]; exact (hrQ g).2)
  exact physical_equal_caps ha hP own S (fun i => (U i).toNat)
    (fun i => ((S i : ℤ)-U i).toNat) Q (fun g => (V g).toNat) (fun g => ((Q g : ℤ)-V g).toNat)
    s q B hS hQ hspl hqpl hsame hpay' hb' h₁ h₂ ds dq

#print axioms physical_equal_caps_int92
end RectangularH3.EarlyTransport46
