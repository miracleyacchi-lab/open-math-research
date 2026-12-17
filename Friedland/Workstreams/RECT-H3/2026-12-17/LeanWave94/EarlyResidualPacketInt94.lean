import EarlyResidualPacketExact94

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

/-- Hall on remaining actual slots, with its integer bookkeeping checked
before conversion to natural prefix lengths. -/
theorem physical_equal_caps_int_packet94 {n a P : Nat} (ha : 3≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S : Fin n → Nat) (Q : Fin a → Nat)
    (U : Fin n → ℤ) (V : Fin a → ℤ) (s q B : Nat)
    (hS : ∀ i, S i≤s) (hQ : ∀ g, Q g≤q)
    (hsame : (∑ i, S i)=∑ g, Q g)
    (hU : ∀ i, 0≤U i) (hV : ∀ g, 0≤V g)
    (hrS : ∀ i, 0≤(S i : ℤ)-U i ∧ (P : ℤ)∣(S i : ℤ)-U i)
    (hrQ : ∀ g, 0≤(Q g : ℤ)-V g ∧ (P : ℤ)∣(Q g : ℤ)-V g)
    (hpay : (∑ i, U i)=∑ g, V g) (hb : (∑ g, V g)≤(B : ℤ))
    (h₁ : B+(s+2*q)≤∑ g, Q g) (h₂ : B+(2*s+q)≤∑ g, Q g) :
    let Sp := fun i => ((S i : ℤ)-U i).toNat
    let Qp := fun g => ((Q g : ℤ)-V g).toNat
    ∃ (hspl : ∀ i, (U i).toNat + Sp i≤S i)
      (ds : ∀ i, P ∣ Sp i) (dq : ∀ g, P ∣ Qp g)
      (e : (Σ i, Fin (Sp i/P)) ≃ (Σ g, Fin (Qp g/P))),
      (∀ u, cyclicAllowed own (fullSuccessor own) u.1 (e u).1) ∧
      ∀ t, cyclicAllowed own (fullSuccessor own) ((labelsFromReceivers e hspl ds dq) t).1 t.1 ∧
        (U ((labelsFromReceivers e hspl ds dq) t).1).toNat ≤
          ((labelsFromReceivers e hspl ds dq) t).2.val := by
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
  obtain ⟨e,he,hf⟩ := physical_equal_caps_packet_exact94 ha hP own S (fun i => (U i).toNat)
    (fun i => ((S i : ℤ)-U i).toNat) Q (fun g => (V g).toNat) (fun g => ((Q g : ℤ)-V g).toNat)
    s q B hS hQ hspl hqpl hsame hpay' hb' h₁ h₂ ds dq
  exact ⟨fun i => (hspl i).le,ds,dq,e,he,hf⟩

#print axioms physical_equal_caps_int_packet94
end RectangularH3.EarlyTransport46
