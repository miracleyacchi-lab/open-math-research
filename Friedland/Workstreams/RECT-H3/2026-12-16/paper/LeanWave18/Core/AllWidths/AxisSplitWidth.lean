import AxisSplitOne

/-! Remove the width condition from every single-pivot rational
period by combining disjointization with the earlier slot profile. -/
namespace RectangularH3.AxisGraph.Split
variable {a b c d g h q : ℕ}

theorem two_room (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : d=2*h) (hL : L a b=d*q+2) (hq : 3≤q) (ha : h+3≤a) :
    h*(q+1)+d.choose 2 ≤ expected a b c := by
  have h₀ := hs.first
  have hb := hs.ordered₁
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hi : d*q = 2*(h*q) := by rw [hd,Nat.mul_assoc]
  have hq' : 3*h ≤ h*q := by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left h hq
  unfold L at hL hR
  have hb' : 3*h+2 ≤ b := by omega
  have h₁ : 3*h*h+2*h+3*b ≤ a*b := by
    calc
      _ = h*(3*h+2)+3*b := by ring
      _ ≤ h*b+3*b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _
      _ = (h+3)*b := by ring
      _ ≤ _ := Nat.mul_le_mul_right b ha
  have h₂ : d.choose 2 ≤ 2*h*h := by
    have hu : d*(d-1) ≤ 4*h*h := by
      calc
        _ ≤ d*d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := by rw [hd];ring
    rw [Nat.choose_two_right]
    rw [Nat.mul_assoc 4] at hu
    rw [Nat.mul_assoc 2]
    omega
  rw [Nat.mul_add,mul_one]
  rw [Nat.mul_assoc 3] at h₁
  rw [Nat.mul_assoc 2] at h₂
  have hh : h ≤ h*h := by
    by_cases he : h=0
    · simp [he]
    · simpa using Nat.mul_le_mul_left h (show 1 ≤ h by omega)
  omega

theorem strict_two (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hh : 2≤h) (hd : d=2*h) (hL : L a b=d*q+2) (hq : 3≤q)
    (ha : h+3≤a) : GridSpan a b c (expected a b c) :=
  strict_one hs hE (by omega) hq (le_refl 2) (by omega) (by rw [hd,Nat.mul_comm] : d=h*2)
    hL (two_room hs hE hd hL hq ha)

theorem strict_fraction_all_widths (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hg : 2 ≤ g) (hh : 2 ≤ h) (hd : d=g*h) (hL : L a b=d*q+g)
    (hq : h+2 ≤ q) (hsmall : g ≤ q+1) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  by_cases hN : (q+1)*h+1≤b
  · exact strict_fraction hs hE hg hh hd hL hq hsmall hN
  have hq' : 3≤q := by omega
  have hmul : d*q=g*(q*h) := by rw [hd];ring
  have h3 : 3*h≤q*h := Nat.mul_le_mul_right _ hq'
  have h2 : 2*(q*h)≤g*(q*h) := Nat.mul_le_mul_right _ hg
  have hL' := hL
  unfold L at hL'
  rw [Nat.add_mul,one_mul] at hN
  have hg2 : g=2 := by
    by_contra! he
    have := Nat.mul_le_mul_right (q*h) (show 3≤g by omega)
    omega
  subst g
  exact strict_two hs hE hh hd hL hq' (by omega)

#print axioms strict_two
#print axioms strict_fraction_all_widths
end RectangularH3.AxisGraph.Split
