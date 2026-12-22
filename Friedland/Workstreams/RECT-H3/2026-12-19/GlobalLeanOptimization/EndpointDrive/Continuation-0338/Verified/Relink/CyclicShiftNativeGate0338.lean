import OuterShiftBudget2033
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Actual forward owner overlap width. -/
def cyclicWidth0338 {a : ℕ} (b : ℕ) (M : Fin a → ℕ) (i : Fin a) : ℕ :=
  M i + M (finRotate a i) - b

/-- A numerical cyclic delivery condition. The single owner word M is
used in every source, receiver, forward pair, and backwards offset. -/
structure CyclicShiftNativeGate0338 (a b c r : ℕ) (M : Fin a → ℕ) : Prop where
  total : (∑ i,M i)=r
  room : ∀ g,M g<b
  ct : ∀ g,M g+M ((finRotate a).symm g)<c
  full : ∀ g,b≤M g+M ((finRotate a).symm g)
  size : ∀ g i,2*cyclicWidth0338 b M i+1≤c-(M g+M ((finRotate a).symm g))
  slot : ∀ g,
    let i := (thirdRotate102 a).symm g
    let t := c-(M g+M ((finRotate a).symm g))
    (cyclicWidth0338 b M i+1)*((M i+t-1)/t)≤b-M g
  delivery : ∀ g,
    let i := (thirdRotate102 a).symm g
    let t := c-(M g+M ((finRotate a).symm g))
    (((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g) : ℕ):ℤ) ≤
      ((cyclicWidth0338 b M i*M i : ℕ):ℤ)

/-- This is an actual GridSpan outlet, not a postulated row-rank condition. -/
theorem grid_of_cyclic_shift_native_gate0338 {a b c r : ℕ} (ha : 4≤a)
    {M : Fin a → ℕ} (h : CyclicShiftNativeGate0338 a b c r M) :
    GridSpan a b c r := by
  apply grid_of_outer_shift_budget2033 ha M h.total id (cyclicWidth0338 b M)
  · intro i
    have hh := h.full (finRotate a i)
    have hm := h.room (finRotate a i)
    rw [Equiv.symm_apply_apply] at hh
    dsimp [cyclicWidth0338]
    omega
  · exact fun g => (h.room g).le
  · exact h.ct
  · exact h.full
  · intro i
    rfl
  · exact h.size
  · exact h.slot
  · exact h.delivery

#print axioms grid_of_cyclic_shift_native_gate0338
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
def cyclicShiftNativeHit0338 (a b c : ℕ) : Prop :=
  ∃ M : Fin a → ℕ, CyclicShiftNativeGate0338 a b c (expected a b c) M

theorem valid_cyclic_shift_native0338 : Valid cyclicShiftNativeHit0338 := by
  rintro a b c hs ⟨M,h⟩
  exact grid_of_cyclic_shift_native_gate0338 hs.first h

#print axioms valid_cyclic_shift_native0338
end RectangularH3.Backwards107
