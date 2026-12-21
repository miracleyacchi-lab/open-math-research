import ThirdG9ActualLargeQMargin0203
import ThirdG9DisjointBridgeBudget0027

namespace RectangularH3.ThirdG9

/-- The physical special recipient has t−q owner points. In signed
coordinates the original gap equality gives the precise radial and
missing-test counts, with no truncated subtraction. -/
theorem g9_actual_special_budget0245 (a b L t q R : ℤ)
    (hL : L=a+b-2) (hGap : R+t*(L-t+1)=a*b) :
    let A := a-(t-q)
    let B := b-(t-q)
    let N := R-(t-q)
    let D := q*(A+B-q-1)
    N+D=A*B := by
  dsimp only
  rw [hL] at hGap
  nlinarith only [hGap]

/-- Every rank at least two of the *special-source* format. The
threshold max(3,q)+1 is the degree bound from the original distinct
one-star placement; rank two pays the one normalized bridge correction. -/
theorem g9_actual_special_loss0245 (t q A B r : ℕ)
    (ht : 6≤t) (hq : 1≤q) (hqt : q+2≤t)
    (ha : t+q+1≤A) (hab : A≤B) (hr : 2≤r) (hrA : r≤A) :
    let W : ℕ := max 3 q+1
    let D : ℚ := (q:ℚ)*((A:ℚ)+B-q-1)
    D*(1-min 1 ((2*(r:ℚ)-1)/(2*W))) + (2-min ((r:ℚ)-1) 2) ≤
      ((A:ℚ)-r)*((B:ℚ)-r) := by
  dsimp only
  let W := max 3 q+1
  let D : ℚ := (q:ℚ)*((A:ℚ)+B-q-1)
  change D*(1-min 1 ((2*(r:ℚ)-1)/(2*W))) + (2-min ((r:ℚ)-1) 2) ≤
      ((A:ℚ)-r)*((B:ℚ)-r)
  have hW : 4≤W := by dsimp [W]; omega
  have hWq : (0:ℚ)<W := by exact_mod_cast (show 0<W by omega)
  have hrq : (2:ℚ)≤r := by exact_mod_cast hr
  have hRA : (r:ℚ)≤A := by exact_mod_cast hrA
  have hAB : (A:ℚ)≤B := by exact_mod_cast hab
  have hAA : (t:ℚ)+q+1≤A := by exact_mod_cast ha
  have htQ : (6:ℚ)≤t := by exact_mod_cast ht
  have hqQ : (1:ℚ)≤q := by exact_mod_cast hq
  have hδ : (2:ℚ)-min ((r:ℚ)-1) 2 ≤ 1 := by
    have hh : (1:ℚ)≤ min ((r:ℚ)-1) 2 := le_min (by linarith) (by norm_num)
    linarith
  by_cases hh : W+1≤r
  · have h : (1:ℚ)≤(2*(r:ℚ)-1)/(2*W) := by
      apply (le_div_iff₀ (by positivity : 0<(2:ℚ)*W)).mpr
      have h' : (W:ℚ)+1≤r := by exact_mod_cast hh
      linarith
    have hr3 : (3:ℚ)≤r := by exact_mod_cast (show 3≤r by omega)
    have h2 : (2:ℚ)≤(r:ℚ)-1 := by linarith
    rw [min_eq_left h,min_eq_right h2,sub_self,mul_zero,sub_self,zero_add]
    exact mul_nonneg (sub_nonneg.mpr hRA) (by linarith)
  · have hR : r≤W := by omega
    have hRq : (r:ℚ)≤W := by exact_mod_cast hR
    have h : (2*(r:ℚ)-1)/(2*W) ≤ 1 := by
      exact (div_le_iff₀ (by positivity : 0<(2:ℚ)*W)).mpr (by linarith)
    rw [min_eq_right h]
    by_cases hLarge : 3≤q
    · have hw : W=q+1 := by dsimp [W]; rw [max_eq_right hLarge]
      rw [hw]
      push_cast
      have hAq : (3:ℚ)≤q := by exact_mod_cast hLarge
      have hTq : (q:ℚ)≤t-2 := by
        have h' : (q:ℚ)+2≤t := by exact_mod_cast hqt
        linarith
      have hR' : (r:ℚ)≤q+1 := by
        rw [hw] at hRq
        exact_mod_cast (show r≤q+1 by omega)
      have hb := g9_actual_large_q_loss_margin0203 (t:ℚ) (q:ℚ) (r:ℚ)
        (A:ℚ) (B:ℚ) htQ hAq hTq hR' hAA hAB
      dsimp [D]
      linarith only [hb,hδ]
    · have hw : W=4 := by dsimp [W]; rw [max_eq_left (by omega : q≤3)]
      have hRq' : (r:ℚ)≤4 := by simpa only [hw,Nat.cast_ofNat] using hRq
      have hqQ' : (q:ℚ)≤2 := by exact_mod_cast (show q≤2 by omega)
      have hN : 0≤D := by
        dsimp [D]
        exact mul_nonneg (by linarith) (by linarith)
      rw [hw,show ((4:ℕ):ℚ)=4 by norm_num]
      have hL : D*(1-(2*(r:ℚ)-1)/(2*4)) ≤ (5:ℚ)/8*D := by
        have hh := mul_le_mul_of_nonneg_left
          (show 1-(2*(r:ℚ)-1)/(2*4)≤(5:ℚ)/8 by linarith) hN
        linarith only [hh]
      have hM : (5:ℚ)/8*D ≤ (5*(q:ℚ)/4)*B := by
        dsimp [D]
        have h' := mul_le_mul_of_nonneg_left
          (show (A:ℚ)+B-q-1≤2*(B:ℚ) by linarith)
          (show 0≤(5:ℚ)/8*q by positivity)
        nlinarith only [h']
      have hb1 : (B:ℚ)≥q+7 := by linarith
      have hlWide : (3-(q:ℚ)/4)*B ≥ (3-(q:ℚ)/4)*((q:ℚ)+7) :=
        mul_le_mul_of_nonneg_left hb1 (by linarith)
      have hlWide' : (3-(q:ℚ)/4)*((q:ℚ)+7) - 4*((q:ℚ)+3) ≥ 1 := by
        have hsq := mul_nonneg (show 0≤(2:ℚ)-q by linarith) (show 0≤(q:ℚ)+13 by linarith)
        nlinarith only [hsq]
      have hh1 : (5*(q:ℚ)/4)*B+1 ≤ ((q:ℚ)+3)*((B:ℚ)-4) :=
        by linarith only [hlWide,hlWide']
      have hrA' : (q:ℚ)+3≤(A:ℚ)-r := by linarith
      have hh2 : ((q:ℚ)+3)*((B:ℚ)-4) ≤ ((A:ℚ)-r)*((B:ℚ)-r) :=
        mul_le_mul hrA' (by linarith) (by linarith) (by linarith)
      linarith only [hL,hM,hh1,hh2,hδ]

#print axioms g9_actual_special_budget0245
#print axioms g9_actual_special_loss0245
end RectangularH3.ThirdG9
