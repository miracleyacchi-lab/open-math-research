import EarlyThirdReceiverCeiling100
import EarlyThirdHallSlack100
import EarlyTwoClassRound103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def thirdBoolWeight100 (j : Bool) : ℕ := if j then 2 else 1

/-- Third-gap chart from the unrounded, padded receiver quotas. This theorem
actually rounds both classes simultaneously and uses the same original labels
through the checked geometric trace. -/
theorem grid_of_third_padded_quotas100 {a b c r m : ℕ}
    (ha : 25 ≤ a) (hm : 348 ≤ m) (hb : 2*m ≤ b)
    (M : Fin a → ℕ) (hR : ∑ i, M i = r)
    (d : Fin a → Bool) (n : Bool → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j})
    (hn₁ : a ≤ 2*n false) (hn₂ : 2*a ≤ 7*n true)
    (hna : ∀ j, n j ≤ a) (hM : ∀ g, m ≤ M g ∧ M g ≤ m+2)
    (weights : ∀ i, thirdBoolWeight100 (d i) = M i+M (finRotate a i)-b)
    (he : ∀ g, 24 ≤ c-(M g+M ((finRotate a).symm g)))
    (hK : ∀ g, m-1 ≤ b-M g) (Z : Fin a → ℕ)
    (hT : (∑ g,Z g)= (∑ i,M (cls false i).val)+2*(∑ i,M (cls true i).val))
    (hN : 2*(∑ g,Z g) ≤ 3*a*(m+2))
    (hZ : ∀ g, m ≤ 4*Z g ∧ 2*Z g ≤ 5*m)
    (hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((r-M g-M ((finRotate a).symm g)) : ℕ) : ℤ) ≤ (Z g : ℤ)) :
    GridSpan a b c r := by
  let N₁ := ∑ i,M (cls false i).val
  let N₂ := ∑ i,M (cls true i).val
  let T := ∑ g,Z g
  have hNt (j : Bool) : n j*m ≤ ∑ i,M (cls j i).val := by
    calc
      _ = ∑ _i : Fin (n j), m := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hM _).1
  have hN₁ : a*m ≤ 2*N₁ := by
    have hs := Nat.mul_le_mul_right m hn₁
    rw [Nat.mul_assoc] at hs
    exact hs.trans (Nat.mul_le_mul_left 2 (hNt false))
  have hN₂ : 2*a*m ≤ 7*N₂ := by
    have hs := Nat.mul_le_mul_right m hn₂
    rw [Nat.mul_assoc 7] at hs
    exact hs.trans (Nat.mul_le_mul_left 7 (hNt true))
  have hT' : N₁+2*N₂=T := hT.symm
  have hTp : 0<T := by
    have h := Nat.mul_pos (by omega : 0<a) (by omega : 0<m)
    omega
  obtain ⟨Q₁,Q₂,hQ₁,hQ₂,hQ⟩ := proportional_two_class_rounding103 Z N₁ N₂ T hTp hT' rfl
    (fun g => round_one_positive100 (by omega) hm hN₁ hN (hZ g).1)
  let Q : Bool → Fin a → ℕ := fun j => if j then Q₂ else Q₁
  have hweights (j : Bool) : thirdBoolWeight100 j ≤ 2 := by cases j <;> decide
  have hbal (j : Bool) : (∑ i,M (cls j i).val)=∑ g,Q j g := by
    cases j
    · exact hQ₁.symm
    · exact hQ₂.symm
  have hn (j : Bool) : 8 ≤ n j := by cases j <;> omega
  have hrat (j : Bool) : 2*a ≤ 7*n j := by cases j <;> omega
  have hhall (j : Bool) := analytic_class_hall100 (P:=thirdBoolWeight100 j+1)
    (fun i => M (cls j i).val) (Q j) hm (hn j) (hrat j) (by have := hweights j; omega)
    (fun i => (hM _).1) (hbal j)
  apply grid_of_pure_numeric_transport102 (by omega) M hR d Q n thirdBoolWeight100
    (fun _ => m+2) (fun _ => 5*m/2) cls
  · intro j; have := hn j; omega
  · exact hna
  · exact fun j i => (hM _).2
  · intro j g
    obtain ⟨h₁,h₂⟩ := rounded_class_upper100 (hZ g).2 (hQ g).1
    cases j
    · exact h₁
    · exact h₂
  · exact hbal
  · intro j i
    rw [paper_sender_degree102 (by omega : 0<a) (by have := hn j; omega)]
    exact (hhall j).1 i
  · intro j g
    have h₂ := (hQ g).2.2.2.1.le
    have h₁ := (hQ g).2.2.2.2.2.1.le
    rw [Nat.mul_comm T] at h₂ h₁
    cases j
    · exact (show 6 ≤ Q₁ g from
        (rounded_class_one_lower100 (by omega) hm hN₁ hN (hZ g).1 h₁).trans' (by decide))
    · exact (show 10 ≤ Q₂ g from
        (rounded_class_two_lower100 (by omega) hm hN₂ hN (hZ g).1 h₂).trans' (by decide))
  · exact fun j => (hhall j).2.1
  · exact fun j => (hhall j).2.2
  · intro g; have := (hM g).2; omega
  · intro g; have := he g; omega
  · intro g
    have hx := weights ((finRotate a).symm g)
    rw [(finRotate a).apply_symm_apply] at hx
    unfold thirdBoolWeight100 at hx
    split at hx <;> omega
  · exact weights
  · intro g j
    have hh := he g
    have hh' := hweights j
    omega
  · intro g
    have hh := third_receiver_ceiling100 hm (he g) (by rw [(hQ g).1]; exact (hZ g).2)
    have hm' := (hM g).2
    simp only [Fintype.sum_bool]
    change _ ≤ b-M g
    simpa only [thirdBoolWeight100, Q, Bool.false_eq_true, if_false, if_true,
      show 1+1=2 from rfl, show 2+1=3 from rfl, Nat.add_comm] using hh.trans (hK g)
  · intro g
    rw [hR]
    have hh := hX g
    rw [← (hQ g).1] at hh
    simpa [Fintype.sum_bool, thirdBoolWeight100, Q, add_comm] using hh

#print axioms grid_of_third_padded_quotas100
end RectangularH3.EarlyTransport46
