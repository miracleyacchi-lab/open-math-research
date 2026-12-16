import PairBudget30

/-! The endpoint carry for padded complete bins. At a cut landing
exactly on a column boundary, the next available tail has full length.
The padded shared endpoint is therefore harmless rather than a special
case omitted by general position. -/
namespace RectangularH3.Four.Bins.PairData
variable {k l m D δ : ℕ} (H : PairData k l m D δ)
def freeTail (m l j : ℕ) := l-j*m%l

include H

omit H in
theorem initial_tail : freeTail m l 0=l := by

  simp [freeTail]

theorem final_tail : freeTail m l (D+2)=δ := by
  have he := H.endpoint
  unfold start at he
  have hg := H.gap
  have hx := Nat.mod_add_div ((D+2)*m) l
  have hy := congrArg (fun r => l*r) he
  rw [Nat.mul_succ] at hy
  rw [mul_comm l k] at hy
  rw [mul_comm m (D+2)] at hg
  unfold freeTail
  omega

theorem tail_step (j : ℕ) (hj : j < D+2) :
    (m%l < freeTail m l j ∧ width k l m j = m/l+1 ∧
      freeTail m l (j+1)+m%l=freeTail m l j) ∨
    (freeTail m l j ≤ m%l ∧ width k l m j = m/l+2 ∧
      freeTail m l (j+1)+m%l=freeTail m l j+l) := by
  have he := H.width_eq j hj
  unfold start at he
  rw [Nat.succ_mul,Nat.add_div H.pos] at he
  have h1 := Nat.mod_lt (j*m) H.pos
  have h2 := Nat.mod_lt m H.pos
  unfold freeTail
  rw [Nat.succ_mul,Nat.add_mod]
  split at he
  · have hr : j*m%l + m%l ≥ l := by omega
    rw [Nat.mod_eq_sub_mod hr,Nat.mod_eq_of_lt (by omega : j*m%l + m%l - l < l)]
    right;omega
  · have hr : j*m%l + m%l < l := by omega
    rw [Nat.mod_eq_of_lt hr]
    left;omega

theorem tail_bounded (j : ℕ) : 1 ≤ freeTail m l j ∧ freeTail m l j ≤ l := by
  have h := Nat.mod_lt (j*m) H.pos
  unfold freeTail
  omega

#print axioms final_tail
#print axioms tail_step
#print axioms tail_bounded
end RectangularH3.Four.Bins.PairData
