import SmallDeficitSpareAxes0338
import SmallDeficitMatching0258
import SmallDeficitSaturation0258
import SmallDeficitLowerClamp0258
import SmallDeficitFiveWindow0258
import SmallDeficitFirstFour0258
namespace RectangularH3.Backwards107

def DirectSmallDeficitInterior0812 (a b c : ℕ) : Prop :=
  b+1<smallRankLow0225 a b (expected a b c) ∧
  (∃ s : ℕ, 0<s ∧ s<L a b ∧
    (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s)) ∧
  c=expected a b c*L a b/deficit a b c ∧
  (expected a b c*L a b)%deficit a b c < (expected a b c%a)*L b c ∧
  (expected a b c*L a b)%deficit a b c < (expected a b c%b)*L a c ∧
  0<deficit a b c%a ∧ 0<deficit a b c%b

theorem small_deficit_interior_of_ancestor_facts0812 {a b c : ℕ}
    (hs : Strict a b c) (htop : c=smallRankHigh0225 a b (expected a b c))
    (hd : deficit a b c≤3*b)
    (hMatch : ¬allBoundaryMatchingHit0702 a b c)
    (hSpare : ¬allPencilSpareHit0243 a b c)
    (hfirst : a=5 → b=5 → c=6 → False)
    (hbottom : a=5 → 10≤b → c=b+1 → False) :
    DirectSmallDeficitInterior0812 a b c := by
  have hL : 0<L a b := by unfold L; have := hs.first; omega
  have hno : ∀ t : ℕ, deficit a b c≠t*L a b :=
    fun t he => hMatch (matching_hit_small_deficit_multiple0258 hs hd he)
  have hlow := (deficit_strict_range0258 hs).1
  have hbL : b+2≤L a b := by unfold L; have := hs.first; omega
  have h3 : deficit a b c<3*L a b := by omega
  have h1 := hno 1
  have h2 := hno 2
  simp only [one_mul] at h1
  have hh : ∃ s : ℕ, 0<s ∧ s<L a b ∧
      (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s) := by
    by_cases he : deficit a b c<2*L a b
    · exact ⟨deficit a b c-L a b,by omega,by omega,.inl (by omega)⟩
    · exact ⟨deficit a b c-2*L a b,by omega,by omega,.inr (by omega)⟩
  have he : deficit a b c≠L a b := h1
  have hcap : smallRankHigh0225 a b (expected a b c)≠Upper a b-1 :=
    fun h => he ((rank_window_saturation0258 hs).1.mp h)
  have htop' : c=expected a b c*L a b/deficit a b c := by
    unfold smallRankHigh0225 at htop hcap
    change c=min (Upper a b-1) (expected a b c*L a b/deficit a b c) at htop
    change min (Upper a b-1) (expected a b c*L a b/deficit a b c)≠Upper a b-1 at hcap
    by_cases h : Upper a b-1≤expected a b c*L a b/deficit a b c
    · exact (hcap (min_eq_left h)).elim
    · rwa [min_eq_right (by omega)] at htop
  have hnoLow : smallRankLow0225 a b (expected a b c)≠b+1 := by
    intro hLo
    have hf := small_deficit_lower_clamped_first_axes0258 hs hd hLo
    have ha := hs.first
    have h5 : a=5 := by
      by_contra! hn
      have h4 : a=4 := by omega
      subst a
      exact hSpare (small_deficit_four_lower_spare_hit0258 hs hLo)
    subst a
    have hc := five_lower_clamp_singleton0258 hs hLo
    have hb : 10≤b := by
      by_contra! hn
      have hB : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by
        have := hs.ordered₁
        omega
      rw [hc] at hMatch hfirst
      rcases hB with rfl|rfl|rfl|rfl|rfl
      · exact hfirst rfl rfl rfl
      all_goals
        apply hMatch
        left
        unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
        decide +kernel
    exact hbottom rfl hb hc
  have hge : b+1≤smallRankLow0225 a b (expected a b c) :=
    le_max_left _ _
  refine ⟨by omega,hh,htop',?_,?_,?_,?_⟩
  · by_contra! hz
    exact hSpare (Or.inr ((spare_top_axes_iff0338 hs htop he).mpr (.inl hz)))
  · by_contra! hz
    exact hSpare (Or.inr ((spare_top_axes_iff0338 hs htop he).mpr (.inr hz)))
  · by_contra! hz
    exact hSpare (spare_hit_deficit_divisor0338 hs (.inl (by omega)))
  · by_contra! hz
    exact hSpare (spare_hit_deficit_divisor0338 hs (.inr (by omega)))

#print axioms small_deficit_interior_of_ancestor_facts0812
end RectangularH3.Backwards107
