import BoundaryPlateau
import CenteredDivisibleIntervalEndpoint
namespace RectangularH3.Upper47Union

def Remain : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c+5 → L a b < deficit a b c →
    ¬ a ∣ deficit a b c → ¬ b ∣ deficit a b c → GridSpan a b c (expected a b c)

theorem verified_union {a b c : ℕ} (hs : Strict a b c) (ha : 25≤a)
    (hc : 2*L a b≤c+5)
    (h : deficit a b c≤L a b ∨ a∣deficit a b c ∨ b∣deficit a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ht | hd
  · exact Boundary.strict_terminal_grid hs ht
  have hl : L a b≤c := by
    have hab := hs.ordered₁
    unfold L at hc ⊢
    omega
  have hdpos : 0<L a b+c := by
    have := hs.ordered₂
    omega
  have hDen : a+b+c-2=L a b+c := by
    have := hs.first
    unfold L
    omega
  have hR : expected a b c≤a*b := by
    rw [expected,hDen,ceilDiv_le_iff_le_mul hdpos,Nat.mul_comm (L a b+c) (a*b)]
    exact Nat.mul_le_mul_left (a*b) (by omega)
  have he : a*b-deficit a b c = expected a b c := by unfold deficit; omega
  apply Centered.grid_without_masks_if_divisible hs hl
  have hd' : a∣a*b-deficit a b c ∨ b∣a*b-deficit a b c :=
    (Centered.expected_sub_dvd_either_iff (show deficit a b c≤a*b from Nat.sub_le _ _)).mpr hd
  rwa [he] at hd'

theorem upper47_of_remain (H : Remain) {a b c : ℕ} (hs : Strict a b c)
    (ha : 25≤a) (ha' : a≤47) (hb : b<4*a) (hc : 2*L a b≤c+5) :
    SpanAt a b c := by
  apply complex_of_grid
  by_cases ht : deficit a b c≤L a b
  · exact verified_union hs ha hc (.inl ht)
  by_cases hA : a∣deficit a b c
  · exact verified_union hs ha hc (.inr (.inl hA))
  by_cases hB : b∣deficit a b c
  · exact verified_union hs ha hc (.inr (.inr hB))
  exact H hs ha ha' hb hc (by omega) hA hB

#print axioms verified_union
#print axioms upper47_of_remain
end RectangularH3.Upper47Union
