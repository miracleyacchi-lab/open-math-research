import CoreFanHigherIterate213

/-! The actual number of occupied rows in the one-extra-mark chart:
start with h=m+1 rows and append exactly m rows. -/
namespace RectangularH3.FortyEight.SmallWide
universe u

instance higherRowsFintype216 {I : Type u} [Fintype I] (n : ℕ) : Fintype (HigherRows213 I n) := by
  induction n with
  | zero => exact ‹Fintype I›
  | succ n ih =>
    change Fintype (Option (HigherRows213 I n))
    infer_instance

theorem higherRows_card216 {I : Type u} [Fintype I] (n : ℕ) :
    Fintype.card (HigherRows213 I n) = Fintype.card I+n := by
  induction n with
  | zero => simp [HigherRows213]
  | succ n ih =>
    change Fintype.card (Option (HigherRows213 I n)) = _
    rw [Fintype.card_option,ih]
    omega

theorem higherOneMarked_card216 (m : ℕ) :
    Fintype.card (HigherRows213 (Option (Fin m)) m) = 2*(m+1)-1 := by
  rw [higherRows_card216,Fintype.card_option,Fintype.card_fin]
  omega

#print axioms higherOneMarked_card216
end RectangularH3.FortyEight.SmallWide
