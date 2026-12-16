import FourOwnerPlan

namespace RectangularH3.FourOwner

/-- Every site of the four-owner cycle meets the checked integer budget.
This packages the exact critical rounding, including common wraparound
via `bit_period`. This result alone does not construct a tangent witness. -/
theorem slots_at_critical {a b c g : ℕ} (hs : Strict a b c)
    (hc : c=L a b+g) (hg : 0<g) (hw : (a*g-1)*(2*a-4+g)<2*b)
    (hd : (b:ℤ)≤2*(fourLow b g:ℤ)) (i : ℤ) :
    let m : ℤ := fourLow b g
    let D := 2*m-b
    let y : ℤ := fourRem b g
    let h : ℤ := fourHigh a b g
    FourSlots a b c (expected a b c) m D y h
      (bit a h i) (bit a h (i+1)) (bit a h (i+2)) (bit a h (i+3)) := by
  intro m D y h
  have ha := hs.first
  have hC := counts_exact hs hc hg hw
  have H := high_window_capacity (b:=b) (t:=g) ha
  have hZ : (a:ℤ)*y≤4*h := by change (a:ℤ)*(fourRem b g:ℤ)≤4*(fourHigh a b g:ℤ); exact_mod_cast H.2
  have hCe : (expected a b c:ℤ) = a*m+h := by
    change (expected a b c:ℤ) = (a:ℤ)*(fourLow b g:ℤ)+(fourHigh a b g:ℤ)
    exact_mod_cast hC
  have hmod : g=2*D+y := by
    dsimp [D,m,y]
    unfold fourLow fourRem
    omega
  have hDP : 0≤D := by dsimp [D,m]; omega
  have hy : 0≤y := by dsimp [y]; omega
  have hh : 0≤h := by dsimp [h]; omega
  have hb := sufficient_width ha hg hw
  have hb' : 3*D+8≤(b:ℤ) := by
    rcases hb with ⟨hh',hq⟩|⟨hh',hq⟩ <;> omega
  have hmp : 1≤m := by dsimp [D] at hDP; omega
  have hcho : (c:ℤ)=a+b-2+2*D+y := by unfold L at hc; omega
  have hh' : h≤(a:ℤ) := by dsimp [h]; exact_mod_cast H.1.le
  have hA : 0<(a:ℤ) := by omega
  have hbts (j : ℤ) : 0≤bit a h j ∧ bit a h j≤1 :=
    ⟨bit_nonneg hA hh j, bit_le_one hA hh' j⟩
  exact four_slots (by omega) hmp hDP hy (by omega) hh hZ (hbts _) (hbts _)
    (hbts _) (hbts _) (cyclic_window ha i) hb' (by dsimp [D]; omega) hcho hCe

#print axioms slots_at_critical
end RectangularH3.FourOwner
