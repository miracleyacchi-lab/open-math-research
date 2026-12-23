module
public import ModularArithmeticBase1059

public section
namespace RectangularH3.Backwards107
theorem modular_true_top_cap1059 {a b c : Nat} (hs : Strict a b c)
    (ht : c = smallRankHigh0225 a b (expected a b c)) (P : Scope) :
    Cap P a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  exact rank_top_cap_any0225 hs hr hE rfl ht P
#print axioms modular_true_top_cap1059
end RectangularH3.Backwards107
