import EarlyPacketSeats53

/-! Read a matched assignment in receiver order, with exactly Q g physical
labels at each receiver. No residue, packet formation, or slot rank claim. -/
namespace RectangularH3.EarlyTransport46

def addPacketOffset {I : Type*} (R : I → ℕ) (P : ℕ) :
    (Σ i, Fin (R i/P) × Fin P) ≃ (Σ i, Fin (R i/P)) × Fin P where
  toFun x := (⟨x.1,x.2.1⟩,x.2.2)
  invFun x := ⟨x.1.1,x.1.2,x.2⟩
  left_inv := by rintro ⟨i,p,t⟩; rfl
  right_inv := by rintro ⟨⟨i,p⟩,t⟩; rfl

def batchNumber {P q : ℕ} (hDvd : P ∣ q) :
    Fin (q/P) × Fin P ≃ Fin q :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hDvd))

def targetResidualSites {I J : Type*} {P : ℕ} {S : I → ℕ} {Q : J → ℕ}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P))) (dQ : ∀ g, P ∣ Q g) :
    (Σ g, Fin (Q g)) ≃ (Σ i, Fin (S i/P) × Fin P) :=
  (Equiv.sigmaCongrRight (fun g => (batchNumber (dQ g)).symm)).trans
    ((addPacketOffset Q P).trans
      ((Equiv.prodCongr e.symm (Equiv.refl _)).trans (addPacketOffset S P).symm))

def labelsFromReceivers {I J : Type*} {P : ℕ} {S U M : I → ℕ} {Q : J → ℕ}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (cap : ∀ i, U i+S i≤M i) (dS : ∀ i, P ∣ S i) (dQ : ∀ g, P ∣ Q g) :
    (Σ g, Fin (Q g)) ↪ (Σ i, Fin (M i)) :=
  (targetResidualSites e dQ).toEmbedding.trans (allPacketLabels U S M cap dS)

theorem labelsFromReceivers_allowed {I J : Type*} {P : ℕ}
    {S U M : I → ℕ} {Q : J → ℕ} {allowed : I → J → Prop}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (cap : ∀ i, U i+S i≤M i) (dS : ∀ i, P ∣ S i) (dQ : ∀ g, P ∣ Q g)
    (ok : ∀ s, allowed s.1 (e s).1) (t : Σ g, Fin (Q g)) :
    allowed ((labelsFromReceivers e cap dS dQ) t).1 t.1 := by
  let k := ((batchNumber (dQ t.1)).symm t.2).1
  change allowed (e.symm ⟨t.1,k⟩).1 t.1
  simpa only [Equiv.apply_symm_apply] using ok (e.symm ⟨t.1,k⟩)

theorem labelsFromReceivers_after {I J : Type*} {P : ℕ}
    {S U M : I → ℕ} {Q : J → ℕ}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (cap : ∀ i, U i+S i≤M i) (dS : ∀ i, P ∣ S i) (dQ : ∀ g, P ∣ Q g)
    (t : Σ g, Fin (Q g)) :
    U ((labelsFromReceivers e cap dS dQ) t).1 ≤
      ((labelsFromReceivers e cap dS dQ) t).2.val := by
  let v := targetResidualSites e dQ t
  change U v.1 ≤ (packetLabels (cap v.1) (dS v.1) v.2).val
  exact packetLabels_after (cap v.1) (dS v.1) v.2

#print axioms labelsFromReceivers_allowed
#print axioms labelsFromReceivers_after
end RectangularH3.EarlyTransport46
