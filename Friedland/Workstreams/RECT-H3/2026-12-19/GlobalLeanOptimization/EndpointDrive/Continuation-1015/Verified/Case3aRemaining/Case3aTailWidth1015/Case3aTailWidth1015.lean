import Case3aIntegerThreshold0959

namespace RectangularH3.Backwards107

/-- Exact width of the unused interval, measured backwards from the raw
plateau boundary. This is arithmetic only, before the official Scope/Cap. -/
theorem case3a_integer_miss_tail_width_1015 {a b c f : ℕ}
    (hf0 : 0 < f)
    (hf : deficit a b c = L a b + f)
    (hc : c ≤ expected a b c * L a b / deficit a b c) :
    let r := expected a b c
    let e := deficit a b c
    let l := L a b
    let C := r*l/e
    let d := r*l%e
    let s := l%f
    let j := C-c
    ¬ ((r-c)*s ≤ r*l-e*c) ↔
      d < (r-C)*s ∧ j ≤ ((r-C)*s-d-1)/(e-s) := by
  dsimp only
  let r := expected a b c
  let e := deficit a b c
  let l := L a b
  let C := r*l/e
  let d := r*l%e
  let s := l%f
  let j := C-c
  change ¬ ((r-c)*s ≤ r*l-e*c) ↔ d < (r-C)*s ∧ j ≤ ((r-C)*s-d-1)/(e-s)
  change c ≤ C at hc
  change e = l+f at hf
  have he0 : 0 < e := by omega
  have hle : l ≤ e := by omega
  have hCR : C ≤ r := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul he0).mpr
    calc
      r*l ≤ r*e := Nat.mul_le_mul_left r hle
      _ < (r+1)*e := Nat.mul_lt_mul_of_pos_right (by omega) he0
  have hlr : e*C+d = r*l := Nat.div_add_mod (r*l) e
  have hj : c+j=C := Nat.add_sub_of_le hc
  have hslt : s < e := (Nat.mod_lt l hf0).trans_le (by omega)
  have hjr : r-c = (r-C)+j := by dsimp [j]; omega
  have hbud : r*l-e*c = d+e*j := by
    calc
      r*l-e*c = (e*C+d)-e*c := by rw [hlr]
      _ = d+e*j := by rw [← hj, Nat.mul_add]; omega
  have hsplit : e*j=(e-s)*j + s*j := by rw [←Nat.add_mul, Nat.sub_add_cancel hslt.le]
  have hquot : 0 < e-s := by omega
  rw [hjr, Nat.add_mul, hbud, hsplit, Nat.mul_comm j s]
  rw [Nat.le_div_iff_mul_le hquot]
  rw [Nat.mul_comm j (e-s)]
  omega

#print axioms case3a_integer_miss_tail_width_1015
end RectangularH3.Backwards107
