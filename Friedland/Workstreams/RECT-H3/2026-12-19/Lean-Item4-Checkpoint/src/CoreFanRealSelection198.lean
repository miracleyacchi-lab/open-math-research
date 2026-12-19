import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Real inequalities deciding the CORE_FANS §2 row count. The only
inputs from the original format are the critical deficit bounds and
the actual upper third-axis inequality. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_real_selection198 {a b L Q U : ℝ}
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b)
    (hL : L=a+b-2)
    (hQlo : 3*b<Q*L) (hQhi : Q≤a*b/(3*L-5))
    (hU : U≤1+5/(L-5)) :
    let q : ℤ := ⌈Q+max 0 (U-1)⌉
    let k : ℝ := (q:ℝ)+2
    let B : ℝ := b-k
    3≤q ∧ q≤8 ∧ 3*(q:ℝ)-2<a+1 ∧
    (q:ℝ)-1<Q*L/B ∧ Q*L/B<(q:ℝ)+1 := by
  let x := Q+max 0 (U-1)
  let q : ℤ := ⌈x⌉
  let k : ℝ := (q:ℝ)+2
  let B : ℝ := b-k
  have hLp : 0<L := by linarith
  have hLm : 0<L-5 := by linarith
  have hden : 0<3*L-5 := by linarith
  have hQ2 : 2<Q := by
    by_contra! h
    nlinarith only [hQlo,mul_le_mul_of_nonneg_right h hLp.le, hL,hA,hb]
  have hquad : 144≤a*(3*a-11) := by nlinarith only [ha,sq_nonneg (a-13)]
  have hsep : a*b/(3*L-5)≤a/3-16/L := by
    apply (div_le_iff₀ hden).2
    have hfrac : 16 / L * (3*L-5) ≤ 48 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hLp).2 (by linarith)
    have hid : a/3*(3*L-5)-a*b = a*(3*a-11)/3 := by rw [hL]; ring
    rw [sub_mul]
    linarith
  have hUL : max 0 (U-1)≤16/L := by
    apply max_le (by positivity)
    have hf : 5/(L-5)≤16/L := by
      apply (div_le_div_iff₀ hLm hLp).2
      linarith
    linarith
  have hax : x≤a/3 := by dsimp [x]; linarith
  have hx : x≤(q:ℝ) := Int.le_ceil x
  have hq : (q:ℝ)<x+1 := Int.ceil_lt_add_one x
  have hxQ : Q≤x := by dsimp [x]; linarith [le_max_left 0 (U-1)]
  have qloR : 2<(q:ℝ) := hQ2.trans_le (hxQ.trans hx)
  have qhiR : (q:ℝ)<9 := by linarith
  have qlo : 3≤q := by
    have h : (2:ℤ)<q := by exact_mod_cast qloR
    omega
  have qhi : q≤8 := by
    have h : q<(9:ℤ) := by exact_mod_cast qhiR
    omega
  have qlb : (3:ℝ)≤q := by exact_mod_cast qlo
  have qub : (q:ℝ)≤8 := by exact_mod_cast qhi
  have Bp : 0<B := by dsimp [B,k]; linarith
  have Bmin : 590≤B := by dsimp [B,k]; linarith
  have Bmax : B<b := by dsimp [B,k]; linarith
  have Qmax : Q≤8 := hxQ.trans (hx.trans qub)
  have dr : a+k-2 ≤ 32 := by dsimp [k]; linarith
  have dn : 3<a+k-2 := by dsimp [k]; linarith
  have hm : Q*(a+k-2)≤256 := by
    exact (mul_le_mul Qmax dr (by linarith) (by norm_num : (0:ℝ)≤8)).trans_eq (by norm_num)
  have hl : 6<Q*(a+k-2) := by
    nlinarith only [mul_pos (sub_pos.mpr hQ2) (sub_pos.mpr dn),hQ2,dn]
  have hupper : Q*(a+k-2)/B<1 := (div_lt_iff₀ Bp).2 (by linarith)
  have hlower : max 0 (U-1)<Q*(a+k-2)/B := by
    apply max_lt (by positivity)
    have h0 : 5/(L-5)≤6/B := by
      apply (div_le_div_iff₀ hLm Bp).2
      linarith
    have h1 : 6/B<Q*(a+k-2)/B := (div_lt_div_iff_of_pos_right Bp).2 hl
    linarith
  have eq : Q*L/B=Q+Q*(a+k-2)/B := by
    field_simp [ne_of_gt Bp]
    dsimp [B]
    rw [hL]
    ring
  change 3≤q ∧ q≤8 ∧ 3*(q:ℝ)-2<a+1 ∧
    (q:ℝ)-1<Q*L/B ∧ Q*L/B<(q:ℝ)+1
  rw [eq]
  refine ⟨qlo,qhi,by linarith,?_,?_⟩
  · dsimp [x] at hq
    linarith
  · linarith [hxQ.trans hx]

#print axioms coreFan_real_selection198
end RectangularH3.FortyEight.SmallWide
