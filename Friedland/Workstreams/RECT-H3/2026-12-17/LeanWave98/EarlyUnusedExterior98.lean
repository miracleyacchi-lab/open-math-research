import EarlyGlobalWeightedSlots96
import EarlyClassRoster96

/-! SECOND_GAP §1, slot-load completion: residual slots consume genuine
unused exterior labels. The derivative delivery margin, rather than an
extra capacity assumption, supplies exactly the required bound. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section
variable {C E : Type} [Fintype C] [Fintype E]

def slotWeight98 (Q j : C → ℕ) {e : ℕ} (he : 0 < e) (h : Fin e) : ℕ :=
  Fintype.card {u : cyclicClassUnits96 Q (fun c => j c+1) // cyclicClassSlot96 he u = h}

theorem slotWeight_sum98 (Q j : C → ℕ) {e : ℕ} (he : 0 < e) :
    (∑ h, slotWeight98 Q j he h) =
      Fintype.card (Σ c : C, Fin (Q c)) + ∑ c, j c * Q c := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun u : cyclicClassUnits96 Q (fun c => j c+1) => cyclicClassSlot96 he u))
  rw [Fintype.card_sigma, weighted_ticket_total96] at h
  change (∑ h, slotWeight98 Q j he h) = _ at h
  rw [h, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.add_mul, one_mul, Finset.sum_add_distrib]
  exact Nat.add_comm _ _

abbrev ExteriorFills98 (Q j : C → ℕ) {e : ℕ} (he : 0 < e) (K : ℕ) :=
  Σ h : Fin e, Fin (K - slotWeight98 Q j he h)

theorem exact_exterior_fills98 (Q j : C → ℕ) {e : ℕ} (he : 0 < e) {K X : ℕ}
    (active : (Σ c : C, Fin (Q c)) ↪ E)
    (hslot : ∀ h, slotWeight98 Q j he h ≤ K)
    (hX : K*e ≤ Fintype.card E + X)
    (hder : X ≤ ∑ c, j c * Q c) :
    Fintype.card (ExteriorFills98 Q j he K) + Fintype.card (Σ c : C, Fin (Q c)) =
      K*e - ∑ c, j c * Q c ∧
    Nonempty (ExteriorFills98 Q j he K ↪ ↥(Set.range active)ᶜ) := by
  classical
  let _ : Fintype (Set.range active) := Fintype.ofFinite _
  let _ : Fintype (↥(Set.range active)ᶜ) := Fintype.ofFinite _
  have heq : Fintype.card (ExteriorFills98 Q j he K) + (∑ h, slotWeight98 Q j he h) = K*e := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_add_distrib]
    calc
      (∑ h, (K-slotWeight98 Q j he h+slotWeight98 Q j he h)) = ∑ _h : Fin e, K :=
        Finset.sum_congr rfl fun h _ => Nat.sub_add_cancel (hslot h)
      _ = K*e := by simp [Nat.mul_comm]
  rw [slotWeight_sum98] at heq
  have hcard : Fintype.card ↥(Set.range active)ᶜ =
      Fintype.card E - Fintype.card (Σ c : C, Fin (Q c)) := by
    rw [Fintype.card_compl_set, Fintype.card_range]
  refine ⟨by omega,Function.Embedding.nonempty_of_card_le ?_⟩
  rw [hcard]
  omega

/-- Original actual labels and their residual injective fillings, specialized
to the two exact inequalities of THIRD_GAP §2. -/
theorem original_exterior_fills98 (Q j : C → ℕ) {e : ℕ} (he : 0 < e) {K X : ℕ}
    (active : (Σ c : C, Fin (Q c)) ↪ E)
    (hload : (∑ c, (j c+1)*((Q c+e-1)/e)) ≤ K)
    (hX : K*e ≤ Fintype.card E + X)
    (hder : X ≤ ∑ c, j c * Q c) :
    Nonempty (ExteriorFills98 Q j he K ↪ ↥(Set.range active)ᶜ) :=
  (exact_exterior_fills98 Q j he active
    (fun h => (weighted_cyclic_capacity96 Q (fun c => j c+1) he h).trans hload)
    hX hder).2

#print axioms exact_exterior_fills98
#print axioms original_exterior_fills98
end
end RectangularH3.EarlyTransport46
