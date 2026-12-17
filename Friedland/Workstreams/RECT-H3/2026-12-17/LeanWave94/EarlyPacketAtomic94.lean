import EarlyPhysicalTransport92

namespace RectangularH3.EarlyTransport46

/-- Every expansion of one receiver packet, independent of the offset within
that packet, uses the exact sender chosen by the original Hall match. -/
theorem residual_packet_atomic94 {I J : Type*} {P : ℕ}
    {S U M : I → ℕ} {Q : J → ℕ}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (cap : ∀ i, U i+S i≤M i) (dS : ∀ i, P ∣ S i) (dQ : ∀ g, P ∣ Q g)
    (g : J) (k : Fin (Q g/P)) (t : Fin P) :
    ((labelsFromReceivers e cap dS dQ) ⟨g, batchNumber (dQ g) (k,t)⟩).1 =
      (e.symm ⟨g,k⟩).1 := by
  change (e.symm ⟨g,((batchNumber (dQ g)).symm (batchNumber (dQ g) (k,t))).1⟩).1 = _
  rw [Equiv.symm_apply_apply]

#print axioms residual_packet_atomic94
end RectangularH3.EarlyTransport46
