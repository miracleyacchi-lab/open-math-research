import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Embedding

/-! From the packet seat equivalence to real disjoint owned labels.
This module contains no tensor rank assumption and uses no native evaluation. -/
namespace RectangularH3.EarlyTransport46

/-- Embed all whole residual packet places into the suffix of one
owner's actual labels. Already spent labels occupy the initial prefix. -/
def packetLabels {used remaining P M : ℕ}
    (hcap : used+remaining≤M) (hDvd : P ∣ remaining) :
    Fin (remaining/P) × Fin P ↪ Fin M :=
  finProdFinEquiv.toEmbedding.trans
    ((finCongr (Nat.div_mul_cancel hDvd)).toEmbedding.trans
      ((Fin.natAddEmb used).trans (Fin.castLEEmb hcap)))

theorem packetLabels_val {used remaining P M : ℕ}
    (hcap : used+remaining≤M) (hDvd : P ∣ remaining)
    (q : Fin (remaining/P) × Fin P) :
    (packetLabels hcap hDvd q).val = used+(q.2.val+P*q.1.val) := rfl

theorem packetLabels_after {used remaining P M : ℕ}
    (hcap : used+remaining≤M) (hDvd : P ∣ remaining)
    (q : Fin (remaining/P) × Fin P) :
    used≤(packetLabels hcap hDvd q).val := by
  rw [packetLabels_val]
  omega

theorem before_ne_packetLabels {used remaining P M : ℕ}
    (hcap : used+remaining≤M) (hDvd : P ∣ remaining)
    (label : Fin M) (hprefix : label.val<used)
    (q : Fin (remaining/P) × Fin P) :
    label≠packetLabels hcap hDvd q := by
  intro h
  have hp := packetLabels_after hcap hDvd q
  rw [←h] at hp
  omega

def allPacketLabels {I : Type*} {P : ℕ} (U S M : I → ℕ)
    (hcap : ∀ i, U i+S i≤M i) (hDvd : ∀ i, P ∣ S i) :
    (Σ i, Fin (S i/P) × Fin P) ↪ (Σ i, Fin (M i)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I)
    (fun i => packetLabels (hcap i) (hDvd i))

/-- Retain the permitted target under physical label assignment. All
places are disjoint globally, not only within each packet. -/
theorem real_labels_of_match {I J : Type*} {P : ℕ} {allowed : I → J → Prop}
    (U S M : I → ℕ) (Q : J → ℕ)
    (hcap : ∀ i, U i+S i≤M i) (hDvd : ∀ i, P ∣ S i)
    (e : (Σ i, Fin (S i/P)) ≃ (Σ g, Fin (Q g/P)))
    (hallowed : ∀ t, allowed t.1 (e t).1) :
    ∃ f : (Σ i, Fin (S i/P) × Fin P) ↪ (Σ i, Fin (M i)),
      ∀ t, (f t).1=t.1 ∧ (f t).2.val≥U t.1 ∧
        allowed t.1 (e ⟨t.1,t.2.1⟩).1 := by
  refine ⟨allPacketLabels U S M hcap hDvd, ?_⟩
  intro t
  exact ⟨rfl,packetLabels_after (hcap t.1) (hDvd t.1) t.2,hallowed ⟨t.1,t.2.1⟩⟩

#print axioms packetLabels_val
#print axioms before_ne_packetLabels
#print axioms real_labels_of_match
end RectangularH3.EarlyTransport46
