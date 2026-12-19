import CoreFanCriticalInput198
import CoreFanRealSelection198
import CoreFanContactMargins198

namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_actual_margins198 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c) :
    let l : ℝ := L a b
    let e : ℝ := deficit a b c
    let Q := e/l
    let U := l/((c:ℝ)-l)
    let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
    let u := Q-1
    e≤(k+1)*((b:ℝ)-1) ∧ Q+1+max U (1/u)≤k ∧
    Q+1+1/u < k*((b:ℝ)-2*k+2)/((b:ℝ)-k+1) ∧
    ((a:ℝ)+k-3)*(u^2-1)/l < u/U-1 := by
  let l : ℝ := L a b
  let e : ℝ := deficit a b c
  let Q := e/l
  let U := l/((c:ℝ)-l)
  let q : ℤ := ⌈Q+max 0 (U-1)⌉
  let k : ℝ := (q:ℝ)+2
  let u := Q-1
  obtain ⟨⟨hUp,hU⟩,hQ,_,hL⟩ := coreFan_critical_input198 s ha hb hc
  have hcastE : (3:ℝ)*b<e := by
    change (3:ℝ)*b < (deficit a b c : ℝ)
    exact_mod_cast hdef
  have haR : (13:ℝ)≤a := by exact_mod_cast ha
  have hAR : (a:ℝ)≤24 := by exact_mod_cast hA
  have hbR : (600:ℝ)≤b := by exact_mod_cast hb
  have hl : 0<l := by linarith
  have qe : Q*l=e := div_mul_cancel₀ _ (ne_of_gt hl)
  have hQa : (3:ℝ)*b<Q*l := by rw [qe]; exact hcastE
  obtain ⟨hq3,hq8,_,_,hy⟩ := coreFan_real_selection198 haR hAR hbR hL hQa hQ hU
  change 3≤q at hq3
  change q≤8 at hq8
  have hq3' : (3:ℝ)≤q := by exact_mod_cast hq3
  have hq8' : (q:ℝ)≤8 := by exact_mod_cast hq8
  have hk : 5≤k := by dsimp [k]; linarith
  have hK : k≤10 := by dsimp [k]; linarith
  have hB : 0<(b:ℝ)-k := by linarith
  change Q*l/((b:ℝ)-k)<(q:ℝ)+1 at hy
  rw [qe] at hy
  have he : e<(k-1)*((b:ℝ)-k) := by
    have he0 := (div_lt_iff₀ hB).1 hy
    have hke : k-1 = (q:ℝ)+1 := by
      change (q:ℝ)+2-1=(q:ℝ)+1
      ring
    rw [hke]
    exact he0
  have hqk : Q+2+max 0 (U-1)≤k := by
    have h := Int.le_ceil (Q+max 0 (U-1))
    change Q+max 0 (U-1)≤(q:ℝ) at h
    dsimp [k]
    linarith
  have hul : (189/100:ℝ)≤u := by
    change (189/100:ℝ)≤Q-1
    have h : (289/100:ℝ)≤Q := by
      apply (le_div_iff₀ hl).2
      linarith
    linarith
  have huh : u≤7 := by
    have h0 := le_max_left (0:ℝ) (U-1)
    dsimp [u]
    linarith
  have hU' : U≤1009/1000 := by
    have h : 5/(l-5)≤9/1000 := (div_le_iff₀ (by linarith : 0<l-5)).2 (by linarith)
    linarith
  exact coreFan_contact_margins198 haR hAR hbR hL hk hK he hqk hul huh hUp hU'

#print axioms coreFan_actual_margins198
end RectangularH3.FortyEight.SmallWide
