import SmallDeficitParabolicRemainder0812
import OfficialD2AfterG290203
namespace RectangularH3.Backwards107

/-- Exact old remainder cut in width/deficit coordinates. This is a
criterion on the actual raw integer rank top, not a candidate catalogue. -/
theorem first_band_remainder_hit_iff0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s)
    (hTop : c=expected a b c*L a b/deficit a b c) :
    remainderActualHit2258 a b c ↔
      3≤s ∧ 2*s≤L a b ∧
      ((a-1)*s-a*s*(s+(a-2))/deficit a b c)*(L a b%s)≤
        a*s*(s+(a-2))%deficit a b c := by
  unfold remainderActualHit2258
  rw [show deficit a b c-L a b=s by omega]
  obtain ⟨hQ,hM⟩ := first_band_exact_residue0812 hs hE hTop
  rw [hQ,hM]

/-- Arbitrary gap in the first interior band on the exact parabolic width
range is already in the historical remainder cut; all real input hypotheses
of this existing construction are supplied by the arithmetic above. -/
theorem first_band_parabolic_remainder_hit0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s)
    (hs' : 3≤s)
    (hTop : c=expected a b c*L a b/deficit a b c)
    (hWide : a*s*(s+(a-2))<deficit a b c) :
    remainderActualHit2258 a b c := by
  have h3s : 3*s≤a*s*(s+(a-2)) := by
    calc
      _ ≤ a*s := Nat.mul_le_mul_right s (by have := hs.first; omega)
      _ = a*s*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hsl : 2*s≤L a b := by omega
  unfold remainderActualHit2258
  rw [show deficit a b c-L a b=s by omega]
  exact ⟨hs',hsl,first_band_parabolic_remainder_slack0812 hs hE (by omega) hTop hWide⟩

/-- A necessary width bound for the true first-band residual, once the
actual historical remainder non-Hit has been supplied by the root. -/
theorem first_band_residual_width_bound0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s) (hs' : 3≤s)
    (hTop : c=expected a b c*L a b/deficit a b c)
    (hNo : ¬remainderActualHit2258 a b c) :
    L a b+s≤a*s*(s+(a-2)) := by
  by_contra! h
  exact hNo (first_band_parabolic_remainder_hit0812 hs hE hs' hTop (by omega))

#print axioms first_band_residual_width_bound0812
#print axioms first_band_remainder_hit_iff0812
#print axioms first_band_parabolic_remainder_hit0812
end RectangularH3.Backwards107
