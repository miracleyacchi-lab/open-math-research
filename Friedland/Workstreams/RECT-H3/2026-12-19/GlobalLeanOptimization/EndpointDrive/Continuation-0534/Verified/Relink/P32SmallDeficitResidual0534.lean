import P31SmallDeficitResidual0450
import P32SmallDeficitLowerEmpty0534
namespace RectangularH3.Backwards107

/-- All true surviving P32 rank tops of the small-deficit leaf have
strict arithmetic lower and upper endpoints. No width bound. Both
remainders and strict Spare tests are transported from the accepted P31
actual residual theorem. -/
theorem p32_small_deficit_exact_arithmetic0534 {a b c : ℕ}
    (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterEvenFiveBottom0450 a b c) (hd : deficit a b c≤3*b) :
    b+1<smallRankLow0225 a b (expected a b c) ∧
    (∃ s : ℕ, 0<s ∧ s<L a b ∧
      (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s)) ∧
    c=expected a b c*L a b/deficit a b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%a)*L b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%b)*L a c ∧
    0<deficit a b c%a ∧ 0<deficit a b c%b := by
  have hh := p31_small_deficit_exact_arithmetic0450 hs htop hp.1 hd
  have hno : smallRankLow0225 a b (expected a b c)≠b+1 := fun h =>
    no_lower_clamp_small_deficit_p32_all0534 hs hd htop h hp
  have hge : b+1≤smallRankLow0225 a b (expected a b c) := by unfold smallRankLow0225; exact le_max_left _ _
  exact ⟨by omega,hh⟩

#print axioms p32_small_deficit_exact_arithmetic0534
end RectangularH3.Backwards107
