import Equations

namespace FACombo.Binary

/-- Above a known bit bound, XOR concatenation is addition. -/
lemma fa_shiftXor (x y k : ℕ) (h : y < 2^k) :
    (x <<< k) ^^^ y = y + 2^k*x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases low : j < k
  · have u := Nat.testBit_mod_two_pow (y + 2^k*x) k j
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, decide_eq_true low, Bool.true_and] at u
    simpa only [decide_eq_false (show ¬ j ≥ k by omega), Bool.false_and,
      Bool.false_xor] using u
  · have u := Nat.testBit_div_two_pow (n := k) (y + 2^k*x) (j-k)
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add,
      Nat.sub_add_cancel (by omega)] at u
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega : k≤j))),
      decide_eq_true (by omega : j≥k), Bool.true_and, Bool.xor_false]
    exact u

lemma fa_rep_mul (s u v n : ℕ) (p : 0 < s) :
    rep s u v n = u % 2^s * rep s 1 v n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, rep]
    split
    · rw [fa_shiftXor _ _ _ (rep_hi _ _ _ _), fa_shiftXor _ _ _ (rep_hi _ _ _ _), ih,
        Nat.mod_eq_of_lt (show 1 < (2:ℕ)^s from one_lt_pow₀ (by decide) p.ne')]
      ring
    · simp [ih]

def fa_sparse (s n v : ℕ) : ℕ :=
  Nat.rec (motive:=fun _=>ℕ) 0 (fun i acc =>
    ((((v >>> i) % 2) <<< (i*s)) ^^^ acc)) n

lemma fa_sparse_eq (s n v : ℕ) (h : 0 < s) : fa_sparse s n v = rep s 1 v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((v >>> n) % 2) <<< (n*s)) ^^^ fa_sparse s n v = _
    rw [ih, rep, Nat.mod_eq_of_lt (show 1 < (2:ℕ)^s from one_lt_pow₀ (by decide) h.ne'),
      Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2^n) with he|he <;> simp [he]

def fa_one (s v j n : ℕ) : ℕ :=
  if j < n then (v % 2^s) <<< (j*s) else 0

lemma fa_one_eq (s v j n : ℕ) : fa_one s v j n = rep s v (2^j) n := by
  induction n with
  | zero => simp [fa_one, rep]
  | succ n ih =>
    rw [rep, ← ih, Nat.testBit_two_pow]
    by_cases h : j = n
    · subst j
      simp [fa_one]
    have e : j < n+1 ↔ j < n := by omega
    simp [fa_one, h, e]

lemma fa_sparse_unit (s n i : ℕ) (pos : 0 < s) (hi : i < n) :
    fa_sparse s n (2^i) = 2^(i*s) := by
  rw [fa_sparse_eq _ _ _ pos, ← fa_one_eq, fa_one, if_pos hi,
    Nat.mod_eq_of_lt (show 1 < (2:ℕ)^s from one_lt_pow₀ (by decide) pos.ne'),
    Nat.shiftLeft_eq, one_mul]

/-- Factor the direct packed binary tensor row.  This is independent of the
dimensions and of any numerical witness. -/
lemma fa_row_eq {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (u v w : ℕ) :
    row a b q u v w = u % (2^a) * fa_sparse a b v * fa_sparse (b*a) q w := by
  unfold row
  rw [fa_rep_mul _ _ _ _ (Nat.mul_pos hb ha),
      Nat.mod_eq_of_lt (rep_hi _ _ _ _),
      fa_rep_mul a u v b ha, fa_sparse_eq _ _ _ ha,
      fa_sparse_eq _ _ _ (Nat.mul_pos hb ha)]
  rfl

/-- Fast packed direct-system row; equivalent to the original FACombo equation
construction for arbitrary dimensions, not an independent matrix. -/
def fa_fastEq (a b r q k : ℕ) (X Y W : ℕ → ℕ) (z : ℕ) : ℕ :=
  if z < r*q then
    (X (z%r) % (2^a) * fa_sparse a b (Y (z%r))) <<< ((z/r)*(b*a))
  else
    let t := (z-r*q)/(a+b)
    let h := (z-r*q)%(a+b)
    if t < q+k then
      let D := if t < q then 1 <<< (t*(b*a)) else fa_sparse (b*a) q (W (t-q))
      if h < a then (fa_sparse a b (Y t) * D) <<< h
      else (X t % (2^a) * D) <<< ((h-a)*a)
    else 0

theorem fa_eq_fastEq {a b r q k : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (X Y W : ℕ → ℕ) (z : ℕ) :
    fa_fastEq a b r q k X Y W z = equations a b r q k X Y W z := by
  unfold fa_fastEq equations
  dsimp only
  split
  next hz =>
    have ht : z/r < q := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using hz)
    rw [fa_row_eq ha hb, fa_sparse_unit _ _ _ (Nat.mul_pos hb ha) ht,
      Nat.shiftLeft_eq]
    ac_rfl
  next hz =>
    generalize (z-r*q)/(a+b) = t
    have hh : (z-r*q)%(a+b) < a+b := Nat.mod_lt _ (by omega)
    generalize (z-r*q)%(a+b) = h at *
    have hw : (if t < q then 1 <<< (t*(b*a)) else fa_sparse (b*a) q (W (t-q))) =
        fa_sparse (b*a) q (wt q W t) := by
      unfold wt
      split
      next ht => rw [fa_sparse_unit _ _ _ (Nat.mul_pos hb ha) ht, Nat.shiftLeft_eq, one_mul]
      next => rfl
    split
    next ht =>
      rw [hw]
      split
      next hh' =>
        rw [fa_row_eq ha hb, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (show (2:ℕ)^h < 2^a from Nat.pow_lt_pow_right (by decide) hh')]
        ac_rfl
      next hh' =>
        rw [fa_row_eq ha hb, Nat.shiftLeft_eq,
          fa_sparse_unit _ _ _ ha (by omega : h-a < b)]
        ac_rfl
    next => rfl

#print axioms fa_eq_fastEq
end FACombo.Binary
