import CoreFanActualMargins198
import CoreFanContactCharge199

/-! Close the two scalar contact regimes at the actual Friedland
parameters. The input is the charge and tight-lift inequality at the
physical quotient, not the assertion that a generic defect exists. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_actual_contact_impossible200 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c) (x y eps : ℝ) (hx : 0≤x) (hX : x<1)
    (hy : 0<y) (heps : 0<eps) :
    let l : ℝ := L a b
    let Q : ℝ := (deficit a b c:ℝ)/l
    let u := Q-1
    let U : ℝ := l/((c:ℝ)-l)
    let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
    ( ((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ higherCharge199 u U x y k eps) ∨
      (x≤((a:ℝ)+k-3)/l ∧
        higherCharge199 u U x y (k*((b:ℝ)-2*k+2)/((b:ℝ)-k+1)) eps) ) → False := by
  let l : ℝ := L a b
  let e : ℝ := deficit a b c
  let Q := e/l
  let U := l/((c:ℝ)-l)
  let k : ℝ := (⌈Q+max 0 (U-1)⌉ : ℤ)+2
  let u := Q-1
  obtain ⟨⟨hUp,_⟩,_,_,hL⟩ := coreFan_critical_input198 s ha hb hc
  have hbR : (600:ℝ)≤b := by exact_mod_cast hb
  have hl : 0<l := by linarith
  have he : (3:ℝ)*b<e := by
    change (3:ℝ)*b < (deficit a b c:ℝ)
    exact_mod_cast hdef
  have hla : l=(a:ℝ)+(b:ℝ)-2 := hL
  have haR : (a:ℝ)≤24 := by exact_mod_cast hA
  have hu : 1≤u := by
    have hQ : (2:ℝ)≤Q := (le_div_iff₀ hl).2 (by linarith)
    dsimp [u]
    linarith
  have hu' : 0<u := by linarith
  obtain ⟨_,hmSmall,hmLarge,hmX⟩ := coreFan_actual_margins198 s ha hA hb hc hdef
  change (((u/(1+U)≤y) ∧ (y<u → (u-y)/(1-x)≤U) ∧ higherCharge199 u U x y k eps) ∨
      (x≤((a:ℝ)+k-3)/l ∧
        higherCharge199 u U x y (k*((b:ℝ)-2*k+2)/((b:ℝ)-k+1)) eps)) → False
  intro Hd
  rcases Hd with ⟨hlo,ht,hq⟩ | ⟨hxL,hq⟩
  · apply higher_small_charge_impossible199 hu hUp hx hX hy hlo heps ht _ hq
    have huv : u+2=Q+1 := by dsimp [u]; ring
    rw [huv]
    exact hmSmall
  · have hprod : x*(u^2-1)≤((a:ℝ)+k-3)/l*(u^2-1) :=
      mul_le_mul_of_nonneg_right hxL (by nlinarith [sq_nonneg (u-1)])
    have hmargin : x*(u^2-1)≤u/U-1 := by
      have hconv : ((a:ℝ)+k-3)/l*(u^2-1) = ((a:ℝ)+k-3)*(u^2-1)/l := by ring
      rw [hconv] at hprod
      exact hprod.trans hmX.le
    have hcrit : (u+1)^2/u = Q+1+1/u := by
      have eQ : u+1=Q := by dsimp [u]; ring
      rw [←eQ]
      field_simp [hu'.ne']; ring
    apply higher_large_charge_impossible199 hu' hUp hx hX hy heps hmargin _ hq
    rw [hcrit]
    exact hmLarge

#print axioms coreFan_actual_contact_impossible200
end RectangularH3.FortyEight.SmallWide
