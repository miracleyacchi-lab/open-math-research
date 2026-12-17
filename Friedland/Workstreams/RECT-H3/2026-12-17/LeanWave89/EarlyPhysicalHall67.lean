import EarlyHallCycle52
import EarlyPacketTargets54

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Same physical packet charges are paid at both ends. Check the scalar
reserve bound in original labels, then route whole residual packets and
return actual distinct labels in receiver order. -/
theorem physical_equal_caps {n a P : ℕ} (ha : 3≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S U Sr : Fin n → ℕ) (Q V Qr : Fin a → ℕ)
    (s q B : ℕ)
    (hS : ∀ i, S i ≤ s) (hQ : ∀ j, Q j ≤ q)
    (hSplitS : ∀ i, U i+Sr i=S i) (hSplitQ : ∀ j, V j+Qr j=Q j)
    (hsame : (∑ i, S i) = ∑ j, Q j)
    (hU : (∑ i, U i) = ∑ j, V j)
    (hV : (∑ j, V j) ≤ B)
    (h₁ : B+(s+2*q)≤∑ j, Q j) (h₂ : B+(2*s+q)≤∑ j, Q j)
    (ds : ∀ i, P∣Sr i) (dq : ∀ j, P∣Qr j) :
    ∃ f : (Σ g, Fin (Qr g)) ↪ (Σ i, Fin (S i)), ∀ t,
      cyclicAllowed own (fullSuccessor own) (f t).1 t.1 ∧
      U (f t).1 ≤ (f t).2.val := by
  have sumS : (∑ i, U i) + (∑ i, Sr i) = ∑ i, S i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hSplitS i)
  have sumQ : (∑ j, V j) + (∑ j, Qr j) = ∑ j, Q j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hSplitQ j)
  have tot : (∑ i, Sr i) = ∑ j, Qr j := by omega
  have capS : ∀ i, Sr i≤s := by
    intro i
    have h := hSplitS i
    have h' := hS i
    omega
  have capQ : ∀ j, Qr j≤q := by
    intro j
    have h := hSplitQ j
    have h' := hQ j
    omega
  obtain ⟨e,he⟩ := match_cyclic_divisible_residual ha own P hP Sr Qr s q
    tot capS capQ (by omega) (by omega) ds dq
  have hcap : ∀ i, U i+Sr i≤S i := fun i => (hSplitS i).le
  refine ⟨labelsFromReceivers e hcap ds dq, fun t => ⟨?_,?_⟩⟩
  · exact labelsFromReceivers_allowed e hcap ds dq he t
  · exact labelsFromReceivers_after e hcap ds dq t

#print axioms physical_equal_caps
end RectangularH3.EarlyTransport46
