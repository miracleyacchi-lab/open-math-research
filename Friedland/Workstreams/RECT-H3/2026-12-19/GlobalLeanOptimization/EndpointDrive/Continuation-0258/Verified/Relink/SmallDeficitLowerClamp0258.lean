import SmallDeficitSaturation0258

namespace RectangularH3.Backwards107

/-- Lower geometric clamp can meet the small-deficit budget only on the
    two true first axes a=4,5; no bound is imposed on width b. -/
theorem small_deficit_at_first_c_iff0258 {a b : Nat} (ha : 4≤a) (hb : a≤b) :
    deficit a b (b+1)≤3*b ↔ a≤5 := by
  let D := L a b+(b+1)
  have hc := strict_ceiling0258 ha hb
  have hS : Strict a b (b+1) := ⟨ha,hb,by omega,by
    have hl := hc.ordered₂; have hu := hc.upper; omega⟩
  have hD : 0<D := by dsimp [D]; omega
  rw [deficit_eq_floor0258 hS]
  change a*b*L a b/D≤3*b ↔ a≤5
  constructor
  · intro h
    by_contra! hn
    have hX : a*L a b = (a-6)*b+a*(a-5)+3*D+3 := by
      have ha1 : a-6+6=a := by omega
      have ha2 : a-5+5=a := by omega
      have l : L a b+2=a+b := by unfold L; omega
      have hl : a*L a b+a*2=a*a+a*b := by
        rw [←Nat.mul_add,←Nat.mul_add,l]
      have h1 : (a-6)*b+6*b=a*b := by rw [←Nat.add_mul,ha1]
      have h2 : a*(a-5)+a*5=a*a := by rw [←Nat.mul_add,ha2]
      have hD' : D=L a b+b+1 := by dsimp [D]; omega
      omega
    have h6 : 6≤a*(a-5) := Nat.mul_le_mul (by omega : 6≤a) (by omega : 1≤a-5)
    have hD3 : D≤3*b := by dsimp [D]; unfold L; omega
    have hY : 3*D+3≤a*L a b := by omega
    have hM := Nat.mul_le_mul_right b hY
    have hB : (3*b+1)*D≤a*b*L a b := by
      rw [Nat.add_mul] at hM
      rw [show (3*b+1)*D=(3*D)*b+D by ring,show a*b*L a b=(a*L a b)*b by ring]
      omega
    have := (Nat.le_div_iff_mul_le hD).mpr hB
    omega
  · intro h
    have hP : a*L a b≤5*L a b := Nat.mul_le_mul_right _ h
    have hX : 5*L a b≤3*D := by dsimp [D]; unfold L; omega
    apply Nat.div_le_of_le_mul
    rw [show a*b*L a b=(a*L a b)*b by ring,
      show D*(3*b)=(3*D)*b by ring]
    exact Nat.mul_le_mul_right _ (hP.trans hX)

theorem small_deficit_lower_clamped_first_axes0258 {a b c : Nat} (hs : Strict a b c)
    (hSmall : deficit a b c≤3*b)
    (hLo : smallRankLow0225 a b (expected a b c)=b+1) : a≤5 := by
  have he := ((rank_window_saturation0258 hs).2).mp hLo
  have hb := strict_ceiling0258 hs.first hs.ordered₁
  have hs0 : Strict a b (b+1) := ⟨hs.first,hs.ordered₁,by omega,by
    have h1 := hb.ordered₂; have h2 := hb.upper; omega⟩
  exact (small_deficit_at_first_c_iff0258 hs.first hs.ordered₁).mp (by
    rw [deficit_eq_floor0258 hs0,←he]; exact hSmall)

#print axioms small_deficit_at_first_c_iff0258
#print axioms small_deficit_lower_clamped_first_axes0258
end RectangularH3.Backwards107
