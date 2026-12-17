import EarlyReceiverJoin56
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! THIRD_GAP §2, equation (2): actual labeled cyclic slots,
their weighted capacities, and the exact number of derivative tickets. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

variable {C : Type*} [Fintype C]

abbrev cyclicClassUnits96 (Q w : C → ℕ) :=
  Σ j : C, Fin (Q j) × Fin (w j)

def cyclicClassSlot96 {Q w : C → ℕ} {e : ℕ} (he : 0 < e)
    (u : cyclicClassUnits96 Q w) : Fin e := receiverSlot he u.2.1

def cyclicWeightedFibre96 {Q w : C → ℕ} {e : ℕ} (he : 0 < e) (z : Fin e) :
    {u : cyclicClassUnits96 Q w // cyclicClassSlot96 he u = z} ≃
      (Σ j : C, {i : Fin (Q j) // receiverSlot he i = z} × Fin (w j)) where
  toFun u := ⟨u.val.1,⟨⟨u.val.2.1,u.property⟩,u.val.2.2⟩⟩
  invFun u := ⟨⟨u.1,⟨u.2.1.val,u.2.2⟩⟩,u.2.1.property⟩
  left_inv := by rintro ⟨⟨j,i,k⟩,h⟩; rfl
  right_inv := by rintro ⟨j,⟨i,h⟩,k⟩; rfl

theorem weighted_cyclic_capacity96 (Q w : C → ℕ) {e : ℕ} (he : 0 < e) (z : Fin e) :
    Fintype.card {u : cyclicClassUnits96 Q w // cyclicClassSlot96 he u = z} ≤
      ∑ j, w j * ((Q j+e-1)/e) := by
  rw [Fintype.card_congr (cyclicWeightedFibre96 he z),Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (w j)]
  exact Nat.mul_le_mul_right _ (receiverSlot_card he z)

theorem weighted_ticket_total96 (Q w : C → ℕ) :
    Fintype.card (cyclicClassUnits96 Q w) = ∑ j, w j * Q j := by
  simp only [cyclicClassUnits96,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,mul_comm]

/-- No collision among the positions of an actual consecutive packet.
The same formula works on the paid prefix and the residual suffix. -/
theorem consecutive_actual_slots96 {Q e p : ℕ} (he : 0 < e) (hp : p ≤ e)
    (start : ℕ) (hs : start + p ≤ Q) :
    Function.Injective (fun k : Fin p =>
      receiverSlot he (⟨start+k.val,by have hk := k.isLt; omega⟩ : Fin Q)) :=
  packetModulo_injective he hp start

/-- The two bounds in (2) give injective assignment to genuine capacity
slots and at least the requested number of enumerated derivative labels.
The source records are embedded before forming slot tickets. -/
theorem class_actual_capacity96 {A : Type*} (Q j : C → ℕ)
    (labels : (Σ c : C, Fin (Q c)) ↪ A)
    {e K X : ℕ} (he : 0 < e)
    (hK : (∑ c, (j c+1)*((Q c+e-1)/e)) ≤ K)
    (hX : X ≤ ∑ c, j c * Q c) :
    (∀ z : Fin e,
      Nonempty ({u : cyclicClassUnits96 Q (fun c => j c+1) //
        cyclicClassSlot96 he u = z} ↪ Fin K)) ∧
    Nonempty (Fin X ↪ cyclicClassUnits96 Q j) ∧
    Function.Injective (fun u : cyclicClassUnits96 Q (fun c => j c+1) =>
      (labels ⟨u.1,u.2.1⟩,u.1,u.2.2.val)) := by
  classical
  refine ⟨fun z => ?_,?_,?_⟩
  · apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (weighted_cyclic_capacity96 Q (fun c => j c+1) he z).trans hK
  · apply Function.Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin,weighted_ticket_total96]
  · rintro ⟨a,i,k⟩ ⟨b,i',k'⟩ h
    have hm := labels.injective (congrArg Prod.fst h)
    cases hm
    have ht := congrArg (fun x : A × C × Nat => x.2.2) h
    exact congrArg (fun q => (⟨a,(i,q)⟩ : cyclicClassUnits96 Q (fun c => j c+1))) (Fin.ext ht)

/-- Exact integer form of the THIRD_GAP §3 receiver estimate:
(2\lceil Q_1/e\rceil+3\lceil Q_2/e\rceil\le K).
The constants are those used in the uniform paper range. -/
theorem third_gap_receiver_ceiling96 {Q₁ Q₂ e m K : ℕ}
    (he : 24 ≤ e) (hm : 348 ≤ m)
    (hZ : 2*(Q₁+2*Q₂) ≤ 5*m) (hK : m-1 ≤ K) :
    2*((Q₁+e-1)/e)+3*((Q₂+e-1)/e) ≤ K := by
  let C₁ := (Q₁+e-1)/e
  let C₂ := (Q₂+e-1)/e
  have h1 : C₁*e ≤ Q₁+e-1 := Nat.div_mul_le_self _ _
  have h2 : C₂*e ≤ Q₂+e-1 := Nat.div_mul_le_self _ _
  have hprod : (2*C₁+3*C₂)*e ≤ 5*m + 5*e := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hlarge : 5*m ≤ (m-6)*e := by
    calc
      _ ≤ (m-6)*24 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ he
  have hfac : (m-6)*e + 5*e = (m-1)*e := by
    rw [← Nat.add_mul,show m-6+5=m-1 by omega]
  have hprod' : (2*C₁+3*C₂)*e ≤ (m-1)*e := hprod.trans (hfac ▸ Nat.add_le_add_right hlarge (5*e))
  exact (Nat.le_of_mul_le_mul_right hprod' (by omega)).trans hK

#print axioms third_gap_receiver_ceiling96
#print axioms weighted_cyclic_capacity96
#print axioms class_actual_capacity96
end RectangularH3.EarlyTransport46
