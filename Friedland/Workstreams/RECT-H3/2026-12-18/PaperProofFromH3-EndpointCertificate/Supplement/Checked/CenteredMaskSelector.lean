import CenteredMaskChoice

namespace RectangularH3.Centered.MaskChoice

/-- Exact archived selector, on the reverse of the ascending
(weight,original-label) token list. Skip if the earlier prefix can
still hit the target. Otherwise take this very label. -/
def choose : List (Nat × Nat) → Nat → List Bool
  | [], _ => []
  | (w, _) :: ws, n =>
    if (bits (ws.map Prod.fst)).testBit n then
      false :: choose ws n else true :: choose ws (n-w)

theorem choose_encodes (ws : List (Nat × Nat)) (n : Nat)
    (ok : (bits (ws.map Prod.fst)).testBit n = true) :
    Encodes (ws.map Prod.fst) (choose ws n) n := by
  induction ws generalizing n with
  | nil =>
    simp [bits, Nat.testBit_one_eq_true_iff_self_eq_zero] at ok
    subst n
    exact .nil
  | cons p ws ih =>
    rcases p with ⟨w,i⟩
    simp only [List.map_cons] at ok ⊢
    simp only [bits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : (bits (ws.map Prod.fst)).testBit n = true
    · simp only [choose,h,if_true]
      exact .skip (ih n h)
    · simp only [choose,h]
      obtain hh | ⟨hw,hh⟩ := ok
      · exact (h hh).elim
      · have he : w + (n-w) = n := by omega
        have htake := Encodes.take (w:=w) (ih _ hh)
        rw [he] at htake
        exact htake

/-- This value is precisely the sum of the weighted labels picked by
the concrete route, before forced labels are reinstated. -/
def value : List (Nat × Nat) → List Bool → Nat
  | (w, _) :: ws, b :: bs => (if b then w else 0) + value ws bs
  | _, _ => 0

theorem value_eq (ws : List (Nat × Nat)) (bs : List Bool) (n : Nat)
    (h : Encodes (ws.map Prod.fst) bs n) : value ws bs = n := by
  induction ws generalizing bs n with
  | nil =>
    cases h
    rfl
  | cons p ws ih =>
    cases h with
    | skip h => simp [value,ih _ _ h]
    | take h => simp [value,ih _ _ h]

theorem choose_exact (ws : List (Nat × Nat)) (n : Nat)
    (ok : (bits (ws.map Prod.fst)).testBit n = true) : value ws (choose ws n) = n :=
  value_eq _ _ _ (choose_encodes ws n ok)

#print axioms choose_exact
end RectangularH3.Centered.MaskChoice

namespace RectangularH3.Centered.MaskChoice

/-- Original label indices, not the positions of weights after sorting. -/
def chosenLabels : List (Nat × Nat) → List Bool → List Nat
  | (_,i) :: ws, bit :: bs =>
    if bit then i :: chosenLabels ws bs else chosenLabels ws bs
  | _, _ => []

def install : List Nat → Nat
  | [] => 0
  | i :: xs => (1 <<< i) ||| install xs

theorem install_test (xs : List Nat) (i : Nat) :
    (install xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [install]
  | cons j xs ih =>
    simp only [install, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero, ih, List.mem_cons]
    constructor
    · rintro (⟨h,k⟩ | h)
      · left; omega
      · exact Or.inr h
    · rintro (h | h)
      · left; subst i; simp
      · exact Or.inr h

def selectorMask (forced : List Nat) (ws : List (Nat × Nat)) (n : Nat) : Nat :=
  install (forced ++ chosenLabels ws (choose ws n))

theorem selectorMask_test (forced : List Nat) (ws : List (Nat × Nat)) (n i : Nat) :
    (selectorMask forced ws n).testBit i = true ↔
      i ∈ forced ∨ i ∈ chosenLabels ws (choose ws n) := by
  simp [selectorMask,install_test]

#print axioms selectorMask_test
end RectangularH3.Centered.MaskChoice
