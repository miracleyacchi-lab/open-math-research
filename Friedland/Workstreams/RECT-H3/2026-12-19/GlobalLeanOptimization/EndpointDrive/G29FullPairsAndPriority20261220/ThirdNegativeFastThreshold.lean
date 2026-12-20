import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic

def bandValue (L s : Nat) := s*(L-s+1)

private theorem band_step {L s : Nat} (hs : s < L) (h₂ : 2*s ≤ L) :
    bandValue L s ≤ bandValue L (s+1) := by
  unfold bandValue
  rw [show L-(s+1)+1=L-s by omega, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega

private theorem band_mono_to {L q s : Nat} (hq : q ≤ L) (h₂ : 2*q ≤ L+2)
    (hs : s ≤ q) : bandValue L s ≤ bandValue L q := by
  induction q with
  | zero =>
    have h : s=0 := by omega
    simp [h]
  | succ q ih =>
    by_cases he : s=q+1
    · subst s; exact le_rfl
    · exact Nat.le_trans (ih (by omega) (by omega) (by omega)) (band_step (by omega) (by omega))

private theorem band_crossing {L E q : Nat} (hq : q≤L) (h₂ : 2*q≤L+2) :
    (∃ s, s<q ∧ bandValue L s≤E ∧ E<bandValue L (s+1)) ↔ E<bandValue L q := by
  constructor
  · rintro ⟨s,hs,_,hhi⟩
    exact Nat.lt_of_lt_of_le hhi (band_mono_to hq h₂ (by omega))
  · intro h
    induction q with
    | zero => simp [bandValue] at h
    | succ q ih =>
      by_cases hb : E < bandValue L q
      · obtain ⟨s,hs,hlo,hhi⟩ := ih (by omega) (by omega) hb
        exact ⟨s,by omega,hlo,hhi⟩
      · exact ⟨q,by omega,by omega,h⟩

/-- A single endpoint replaces the scan of all canonical indices. -/
def fastBand (a b : Nat) : Bool :=
  let E := a*b-literalRank a b
  let L := a+b-2
  let q := min a ((E-1)/L+1)
  decide (0<E ∧ E<bandValue L q)

theorem fastBand_eq_any {a b : Nat} (ha : 9≤a) (hab : a≤b) :
    fastBand a b = (List.range a).any (negativeAt a b) := by
  apply Bool.eq_iff_iff.mpr
  let E := a*b-literalRank a b
  let L := a+b-2
  let q := min a ((E-1)/L+1)
  have hL : 0<L := by dsimp [L]; omega
  have hqa : q≤a := min_le_left _ _
  have hqL : q≤L := by dsimp [L]; omega
  have hq₂ : 2*q≤L+2 := by dsimp [L]; omega
  simp only [fastBand, decide_eq_true_eq, List.any_eq_true, List.mem_range, negativeAt]
  change (0<E ∧ E<bandValue L q) ↔
    ∃ s, s<a ∧ (s*(L-s+1)≤E ∧ E<(s+1)*(L-s) ∧ s*L<E)
  constructor
  · rintro ⟨he,hq⟩
    obtain ⟨s,hs,hlo,hhi⟩ := (band_crossing hqL hq₂).mpr hq
    have hs' : s≤(E-1)/L := by dsimp [q] at hs; have := min_le_right a ((E-1)/L+1); omega
    have hm := (Nat.le_div_iff_mul_le hL).mp hs'
    have hd : (s+1)*(L-s) = bandValue L (s+1) := by
      unfold bandValue
      rw [show L-(s+1)+1=L-s by omega]
    exact ⟨s,by omega,hlo,hd.symm ▸ hhi,by omega⟩
  · rintro ⟨s,hs,hlo,hhi,hm⟩
    have he : 0<E := by omega
    have hu := (Nat.le_div_iff_mul_le hL).mpr (show s*L≤E-1 by omega)
    have hs' : s<q := by dsimp [q]; omega
    have hd : (s+1)*(L-s) = bandValue L (s+1) := by
      unfold bandValue
      rw [show L-(s+1)+1=L-s by omega]
    exact ⟨he,(band_crossing hqL hq₂).mp ⟨s,hs',hlo,hd ▸ hhi⟩⟩

#print axioms fastBand_eq_any
end RectangularH3.ThirdNegativeArithmetic
