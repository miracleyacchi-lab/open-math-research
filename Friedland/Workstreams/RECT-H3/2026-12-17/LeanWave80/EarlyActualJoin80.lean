import EarlyReceiverJoin56
import EarlyPacketTargets54

namespace RectangularH3.EarlyTransport46

/-- Merge the actual matched residual suffix with the given exceptional prefix. -/
def actualMergedLabels80 {I J : Type*} {P : ℕ} {S U M : I → ℕ} {X Q : J → ℕ}
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (cap : ∀ i, U i+S i≤M i) (dS : ∀ i, P ∣ S i) (dQ : ∀ g, P ∣ Q g)
    (exception : (Σ g, Fin (X g)) ↪ (Σ i, Fin (M i)))
    (hEx : ∀ t, (exception t).2.val < U (exception t).1) :
    (Σ g, Fin (X g+Q g)) ↪ (Σ i, Fin (M i)) :=
  prefixSuffixJoin exception (labelsFromReceivers e cap dS dQ) hEx
    (labelsFromReceivers_after e cap dS dQ)

#print axioms actualMergedLabels80
end RectangularH3.EarlyTransport46
