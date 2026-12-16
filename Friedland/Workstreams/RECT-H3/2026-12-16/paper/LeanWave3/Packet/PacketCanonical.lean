import PacketPrimary

/-!
# Canonical balanced primary gate at the exact critical rank

The cyclic counts are those of LOWER §2. The proof of their sum is
telescopic, with natural subtraction justified explicitly. The examples
are exact kernel computations of only the integer gate, not rank tests.
-/
namespace RectangularH3.Packet

variable {a b c r : ℕ}

def countAt (a r i : ℕ) : ℕ := ((i+1)*r)/a - (i*r)/a

theorem count_sum_range (a r n : ℕ) : (∑ i ∈ Finset.range n, countAt a r i) = n*r/a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,countAt]
    have hm : n*r/a ≤ (n+1)*r/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ n))
    exact Nat.add_sub_of_le hm

theorem count_sum (ha : 0 < a) (r : ℕ) : (∑ i : Fin a, countAt a r i.val) = r := by
  rw [Finset.sum_fin_eq_sum_range]
  refine Eq.trans (b := ∑ i ∈ Finset.range a, countAt a r i) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [count_sum_range,Nat.mul_div_cancel_left _ ha]

def CanonicalPrimary (a b c : ℕ) : Prop :=
  let R := expected a b c
  ∀ i : Fin a, PrimaryCut b c R
    (countAt a R (finRotate a (finRotate a i)).val)
    (countAt a R (finRotate a i).val) (countAt a R i.val)

instance (a b c : ℕ) : Decidable (CanonicalPrimary a b c) := by
  unfold CanonicalPrimary
  infer_instance

theorem canonical_gate (hs : Strict a b c) (h : CanonicalPrimary a b c) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_primary hs
  exact ⟨fun i => countAt a (expected a b c) i.val,count_sum (by have := hs.first; omega) _,h⟩

/-- This test does not require a | R or a parity assumption. -/
theorem lower_13_20_38 : GridSpan 13 20 38 (expected 13 20 38) := by
  apply canonical_gate
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · decide +kernel

theorem lower_13_30_51 : GridSpan 13 30 51 (expected 13 30 51) := by
  apply canonical_gate
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · decide +kernel

end RectangularH3.Packet

#print axioms RectangularH3.Packet.canonical_gate
#print axioms RectangularH3.Packet.lower_13_20_38
#print axioms RectangularH3.Packet.lower_13_30_51
