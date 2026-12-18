import Mathlib.Tactic

namespace RectangularH3.SmallWide.AtlasMinimum152

/-- Exact cost gap in MARKED_ATLAS §2.  The integer g is represented by Nat,
but the value of the cost gap or its forward difference may be negative. -/
def F (k B A c w E Z : ℤ) (g : ℕ) : ℤ :=
  k*B*g - k*(k-1)*min (g : ℤ) Z + max 0 (A-c*g) - (w+g)*(E-w-g)

theorem min_step (Z g : ℤ) :
    min (g+1) Z - min g Z = if g < Z then 1 else 0 := by
  split <;> omega

theorem clamp_step (x c : ℤ) (hc : 0 ≤ c) :
    max 0 x - max 0 (x-c) = max 0 (min c x) := by
  by_cases h0 : x ≤ 0
  · rw [max_eq_left h0, max_eq_left (by omega), min_eq_right (by omega), max_eq_left h0]
    rfl
  · by_cases h1 : c ≤ x
    · rw [max_eq_right (by omega), max_eq_right (by omega), min_eq_left h1, max_eq_right hc]
      ring
    · rw [max_eq_right (by omega), max_eq_left (by omega), min_eq_right (by omega),
          max_eq_right (by omega)]
      ring

def diff (k B A c w E Z : ℤ) (g : ℕ) : ℤ :=
  2*(w+g)+1-E+k*B - k*(k-1)*(if (g : ℤ)<Z then 1 else 0) -
    max 0 (min c (A-c*g))

theorem forward (k B A c w E Z : ℤ) (g : ℕ) (hc : 0 ≤ c) :
    F k B A c w E Z (g+1) - F k B A c w E Z g = diff k B A c w E Z g := by
  have hm := min_step Z (g : ℤ)
  have ht := clamp_step (A-c*g) c hc
  unfold F diff
  push_cast
  rw [show A - c * ((g:ℤ) + 1) = (A-c*g)-c by ring]
  rw [show min ((g:ℤ)+1) Z = min (g:ℤ) Z+(if (g:ℤ)<Z then 1 else 0) by omega]
  rw [show max 0 (A-c*g-c) = max 0 (A-c*g)-max 0 (min c (A-c*g)) by omega]
  ring

theorem diff_strictMono (k B A c w E Z : ℤ) (hk : 1 ≤ k) (hc : 0 ≤ c) :
    StrictMono (diff k B A c w E Z) := by
  intro i j hij
  have hij' : (i:ℤ) < j := by exact_mod_cast hij
  have hkm : 0 ≤ k*(k-1) := mul_nonneg (by omega) (by omega)
  have hi : (if (j:ℤ)<Z then (1:ℤ) else 0) ≤ (if (i:ℤ)<Z then 1 else 0) := by
    split <;> split <;> omega
  have hs := mul_le_mul_of_nonneg_left hi hkm
  have ht : max 0 (min c (A-c*j)) ≤ max 0 (min c (A-c*i)) := by
    apply max_le_max_left
    apply min_le_min_left
    have := mul_le_mul_of_nonneg_left hij'.le hc
    linarith
  unfold diff
  linarith

/-- Local sign checks certify a global minimum on the integer interval.
The test at a missing neighbour is omitted, including a singleton interval. -/
theorem min_at_sign_switch (k B A c w E Z : ℤ) (hk : 1 ≤ k) (hc : 0 ≤ c)
    {lo p hi : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi)
    (hneg : lo < p → diff k B A c w E Z (p-1) ≤ 0)
    (hpos : p < hi → 0 ≤ diff k B A c w E Z p) :
    ∀ g, lo ≤ g → g ≤ hi → F k B A c w E Z p ≤ F k B A c w E Z g := by
  have mono := (diff_strictMono k B A c w E Z hk hc).monotone
  intro g hglo hghi
  by_cases hgp : p ≤ g
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hgp
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : p+n < hi := by omega
      have hh := hpos (by omega)
      have hs := le_trans hh (mono (show p≤p+n by omega))
      have hstep := forward k B A c w E Z (p+n) hc
      have ht := ih (by omega) (by omega) (by omega)
      rw [← Nat.add_assoc]
      omega
  · have hleft : ∀ n, lo ≤ p-n → F k B A c w E Z p ≤ F k B A c w E Z (p-n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hp
        by_cases hn : p ≤ n
        · simpa [Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le (show p ≤ n+1 by omega)]
            using ih (by omega)
        · have hprev : p-(n+1)+1 = p-n := by omega
          have hs := le_trans (mono (show p-(n+1) ≤ p-1 by omega)) (hneg (by omega))
          have hd := forward k B A c w E Z (p-(n+1)) hc
          rw [hprev] at hd
          have ht := ih (by omega)
          omega
    have := hleft (p-g) (by omega)
    simpa [show p-(p-g)=g by omega] using this

#print axioms min_at_sign_switch

end RectangularH3.SmallWide.AtlasMinimum152
