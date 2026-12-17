import Mathlib.Data.List.Basic

namespace RectangularH3.Centered.MaskChoice

/-- Weighted binary choices, with exactly one bit per token. -/
inductive Encodes : List Nat → List Bool → Nat → Prop
  | nil : Encodes [] [] 0
  | skip {w ws bs n} : Encodes ws bs n → Encodes (w :: ws) (false :: bs) n
  | take {w ws bs n} : Encodes ws bs n → Encodes (w :: ws) (true :: bs) (w+n)

/-- Scalar prefix recurrence underlying the arithmetic mask search. -/
def reachable : List Nat → Nat → Bool
  | [], n => n == 0
  | w :: ws, n => reachable ws n || (decide (w ≤ n) && reachable ws (n-w))

theorem sound_complete (ws : List Nat) (n : Nat) :
    reachable ws n = true ↔ ∃ bs, Encodes ws bs n := by
  induction ws generalizing n with
  | nil =>
    constructor
    · simp [reachable]
      intro h
      subst n
      exact ⟨[], .nil⟩
    · rintro ⟨bs,h⟩
      cases h
      rfl
  | cons w ws ih =>
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨hw,h⟩)
      · obtain ⟨bs,hbs⟩ := (ih n).mp h
        exact ⟨false :: bs, .skip hbs⟩
      · obtain ⟨bs,hbs⟩ := (ih (n-w)).mp h
        have he : w + (n-w) = n := by omega
        exact ⟨true :: bs, he ▸ Encodes.take hbs⟩
    · rintro ⟨bs,hbs⟩
      cases hbs with
      | skip h => exact Or.inl ((ih _).mpr ⟨_,h⟩)
      | take h =>
        exact Or.inr ⟨by omega, (ih _).mpr ⟨_, by simpa only [Nat.add_sub_cancel_left] using h⟩⟩

theorem encodes_length {ws bs n} (h : Encodes ws bs n) : bs.length = ws.length := by
  induction h <;> simp_all

/-- Forced-to-secondary tokens are first debited. A receipt for the
remaining tokens gives actual choices after reinstating all forced bits. -/
theorem force_prefix (forced free : List Nat) (y : Nat) (hy : forced.sum ≤ y)
    (h : reachable free (y - forced.sum) = true) :
    ∃ bs, Encodes (forced ++ free) (List.replicate forced.length true ++ bs) y := by
  obtain ⟨bs, hs⟩ := (sound_complete free _).mp h
  have append_true (fs : List Nat) (n : Nat) (hs : Encodes free bs n) :
      Encodes (fs ++ free) (List.replicate fs.length true ++ bs) (fs.sum+n) := by
    induction fs with
    | nil => simpa using hs
    | cons w ws ih => simpa [List.replicate_succ, Nat.add_assoc] using Encodes.take ih
  exact ⟨bs, by simpa [Nat.add_sub_of_le hy] using append_true forced _ hs⟩

/-- The efficient bitset recurrence, with the same update as the archived
Python search. Right-fold processes the input tokens from last to first. -/
def bits : List Nat → Nat
  | [] => 1
  | w :: ws => bits ws ||| (bits ws <<< w)

theorem bit_eq_reachable (ws : List Nat) (n : Nat) :
    (bits ws).testBit n = reachable ws n := by
  induction ws generalizing n with
  | nil =>
    apply Bool.eq_iff_iff.mpr
    simp [bits, reachable, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons w ws ih =>
    simp only [bits, reachable, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ge_iff_le]

theorem mask_of_bit (forced free : List Nat) (y : Nat) (hy : forced.sum ≤ y)
    (ok : (bits free).testBit (y - forced.sum) = true) :
    ∃ bs, Encodes (forced ++ free) (List.replicate forced.length true ++ bs) y := by
  rw [bit_eq_reachable] at ok
  exact force_prefix forced free y hy ok

#print axioms bit_eq_reachable
#print axioms mask_of_bit
#print axioms sound_complete
#print axioms force_prefix
end RectangularH3.Centered.MaskChoice
