import ShortPlateau

namespace RectangularH3.G59
open scoped Nat

theorem easy_deficit {a b c k d : ℕ} 
    (hb : b ≤ c) (hu : c-b ≤ a-2) (hk : b+c ≤ 2*k+(a-2)) (hd : k ≤ d) :
    b-d + (c-d) ≤ a-2 := by
  by_cases h : d ≤ b <;> omega

theorem floor_critical {a b c : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c+2 < a+b) :
    a*(b+c-a+2) < 4*expected a b c := by
  let D := a+b+c-2
  let r := expected a b c
  have hp : 0 < D := by dsimp [D]; omega
  have hr : a*b*c ≤ D*r := (ceilDiv_le_iff_le_mul hp).1 (le_refl _)
  have hD : (D : ℤ) = (a : ℤ)+b+c-2 := by dsimp [D]; omega
  have hs : ((b+c-a+2 : ℕ) : ℤ) = (b : ℤ)+c-a+2 := by omega
  have hdiff : (0 : ℤ) < ((a : ℤ)-2)^2 - ((c : ℤ)-b)^2 := by
    rw [show ((a : ℤ)-2)^2 - ((c : ℤ)-b)^2 =
      ((a : ℤ)-2-((c : ℤ)-b))*((a : ℤ)-2+((c : ℤ)-b)) by ring]
    exact mul_pos (by omega) (by omega)
  have hh : (a : ℤ)*(b+c-a+2 : ℕ)*(D : ℤ) < 4*((a : ℤ)*b*c) := by
    rw [hD,hs]
    have hident : 4*((a : ℤ)*b*c) -
        (a : ℤ)*((b : ℤ)+c-a+2)*((a : ℤ)+b+c-2) =
        (a : ℤ)*(((a : ℤ)-2)^2-((c : ℤ)-b)^2) := by ring
    exact sub_pos.mp (hident ▸ mul_pos (by omega) hdiff)
  have hn : a*(b+c-a+2)*D < 4*(a*b*c) := by exact_mod_cast hh
  have hm := hn.trans_le (Nat.mul_le_mul_left 4 hr)
  rw [show 4*(D*r) = (4*r)*D by ring] at hm
  exact Nat.lt_of_mul_lt_mul_right hm

/-- Critical slope leaves only the easy deficit or the one-unit repair. -/
theorem dichotomy {a b c : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c+2 < a+b) :
    let k := 2*expected a b c/a
    b+c ≤ 2*k+(a-2) ∨ b+c = 2*k+(a-1) := by
  let r := expected a b c
  let k := 2*r/a
  have hn := Nat.mod_lt (2*r) (by omega : 0<a)
  have hd := Nat.mod_add_div (2*r) a
  change (2*r)%a + a*k = 2*r at hd
  have hr := floor_critical ha hab hbc hc
  change a*(b+c-a+2) < 4*r at hr
  have hu : a*(2*k+2) = 2*(a*k)+2*a := by ring
  have hlt : 4*r < a*(2*k+2) := by omega
  have hk := Nat.lt_of_mul_lt_mul_left (hr.trans hlt)
  change b+c ≤ 2*k+(a-2) ∨ b+c = 2*k+(a-1)
  omega

#print axioms easy_deficit
#print axioms dichotomy
end RectangularH3.G59
