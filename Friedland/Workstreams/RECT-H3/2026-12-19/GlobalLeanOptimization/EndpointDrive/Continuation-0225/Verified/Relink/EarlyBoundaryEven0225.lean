import OfficialAfterAllPencilSpare0243
import OuterSpareArithmetic2333
import Plateau

namespace RectangularH3.Backwards107

theorem expected_even_boundary0225 {a b c m : ℕ} (hc : 0<c) (hL : c=L a b)
    (hm : 0<m) (hr : a*b=2*m) :
    expected a b c=m := by
  have hD : a+b+c-2=2*c := by unfold L at hL; omega
  unfold expected
  rw [hD,ceil_eq_iff (by omega : 0<2*c) hm]
  constructor
  · calc
      _ = c*(2*(m-1)) := by ring
      _ < c*(a*b) := Nat.mul_lt_mul_of_pos_left (by omega) hc
      _ = a*b*c := by ring
  · calc
      _ = c*(a*b) := by ring
      _ = (2*c)*m := by rw [hr]; ring
      _ ≤ _ := Nat.le_refl _

theorem early_boundary_even_actual_hit0225 {a b c : ℕ} (hs : Strict a b c)
    (hl : c=L a b) (hp : b%2=0 ∨ a%2=0) : allPencilSpareHit0243 a b c := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  rcases hp with he|he
  · let k := b/2
    have hb2 : b=2*k := by dsimp [k]; omega
    have hk : 0<a*k := Nat.mul_pos (by omega) (by omega)
    have hR : expected a b c=a*k := expected_even_boundary0225 (by omega) hl hk (by rw [hb2]; ring)
    exact Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hR))
  · let k := a/2
    have ha2 : a=2*k := by dsimp [k]; omega
    have hk : 0<b*k := Nat.mul_pos (by omega) (by omega)
    have hR : expected a b c=b*k := expected_even_boundary0225 (by omega) hl hk (by rw [ha2]; ring)
    obtain ⟨_,_,hceil,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
    change a*b*c≤(a+b+c-2)*expected a b c at hceil
    rw [hR,show a+b+c-2=b+L a c by unfold L; omega] at hceil
    have hdiv : b*(a*c)≤b*(b*k+k*L a c) := by
      calc
        _ = a*b*c := by ring
        _ ≤ (b+L a c)*(b*k) := hceil
        _ = _ := by ring
    apply Or.inr
    apply Or.inr
    change a*c≤expected a b c+(expected a b c/b)*L a c
    rw [hR,Nat.mul_div_cancel_left k (by omega : 0<b)]
    exact Nat.le_of_mul_le_mul_left hdiv (by omega)

#print axioms early_boundary_even_actual_hit0225
end RectangularH3.Backwards107
