import FAV24PacketOrders2039
import Packet34Arms2039

open scoped BigOperators
namespace RectangularH3.FA2039S

/-- The actual destination ordinal at a main evaluation is precisely
min(w,u), where w enumerates the d chosen kernel coordinates. -/
lemma mainPick_destination2039 {k q d : ℕ} (fit : d+1≤k)
    (u : Fin k) (w : Fin d) :
    min (mainPick2039 (q:=q) fit u w).val u.val = min w.val u.val := by
  change min (if w.val<u.val then w.val else w.val+1) u.val=min w.val u.val
  by_cases h : w.val<u.val
  · rw [if_pos h]
  · rw [if_neg h, min_eq_right (by omega),min_eq_right (by omega)]

lemma count_ge2039 (d v : ℕ) :
    (∑w∈Finset.range d,if v≤w then 1 else 0)=d-v := by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Finset.sum_range_succ,ih]
    split <;> omega

/-- Literal incidence per destination j, derived from the actual
selected-index map rather than merely copying the paper's weight formula. -/
theorem actual_arm34_incidence2039 {d j : ℕ} (hj : j<d) (v : ℕ) :
    (∑w∈Finset.range d,if min w v=j then 1 else 0)=FAHall2039.arm34 d j v := by
  unfold FAHall2039.arm34
  by_cases hl:j<v
  · rw [if_pos hl]
    have eq (w : ℕ) : (min w v=j)↔w=j := by
      by_cases hw : w≤v
      · rw [min_eq_left hw]
      · rw [min_eq_right (by omega)]
        omega
    simp only [eq]
    simp [hj]
  · rw [if_neg hl]
    by_cases he:j=v
    · subst j
      rw [if_pos rfl]
      have eq (w : ℕ) : (min w v=v)↔v≤w := by omega
      simp only [eq]
      exact count_ge2039 d v
    · rw [if_neg he]
      apply Finset.sum_eq_zero
      intro w _
      have h : min w v≠j := by omega
      simp [h]

/-- Main m=d or terminal v<m≤d: actual binary destination choices
count exactly the previously accepted slot34 integer predicate. -/
theorem actual_slot34_incidence2039 (d m start mask v : ℕ)
    (hd : m≤d) (coverage : ∀w<d,min w v<m) :
    (∑w∈Finset.range d,if mask.testBit (start+min w v) then 1 else 0)=
      FAHall2039.slot34 d m start mask v := by
  classical
  unfold FAHall2039.slot34
  calc
    _ = ∑w∈Finset.range d,∑j∈Finset.range m,
        if mask.testBit (start+j) then (if min w v=j then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      have hm := coverage w (Finset.mem_range.mp hw)
      by_cases h : mask.testBit (start+min w v)=true
      · simp only [h,if_true]
        symm
        rw [Finset.sum_eq_single (min w v)]
        · simp [h]
        · intro j _ hj
          simp [Ne.symm hj]
        · simp [hm]
      · simp only [h,Bool.false_eq_true,if_false]
        symm
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j=min w v
        · simp [hj,h]
        · simp [Ne.symm hj]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : mask.testBit (start+j)=true
      · simp only [h,if_true]
        exact actual_arm34_incidence2039 (by have := Finset.mem_range.mp hj;omega) v
      · simp [h]

theorem actual_main_slot34_2039 (d mask v : ℕ) :
    (∑w∈Finset.range d,if mask.testBit (min w v) then 1 else 0)=
      FAHall2039.slot34 d d 0 mask v := by
  simpa using actual_slot34_incidence2039 d d 0 mask v le_rfl (by omega)

theorem actual_tail_slot34_2039 (d q mask v : ℕ) (hq : q≤d) (hv : v<q) :
    (∑w∈Finset.range d,if mask.testBit (d+min w v) then 1 else 0)=
      FAHall2039.slot34 d q d mask v :=
    actual_slot34_incidence2039 d q d mask v hq (by omega)

#print axioms mainPick_destination2039
#print axioms actual_arm34_incidence2039
#print axioms actual_slot34_incidence2039
#print axioms actual_main_slot34_2039
#print axioms actual_tail_slot34_2039
end RectangularH3.FA2039S
