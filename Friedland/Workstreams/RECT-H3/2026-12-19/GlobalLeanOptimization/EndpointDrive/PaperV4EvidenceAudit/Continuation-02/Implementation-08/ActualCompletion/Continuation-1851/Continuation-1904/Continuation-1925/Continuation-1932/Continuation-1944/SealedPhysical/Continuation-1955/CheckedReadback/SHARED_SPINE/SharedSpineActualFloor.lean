import SharedSpineChargeReduction
import ThirdReducedActualBudget

namespace RectangularH3.SharedSpine
open scoped Nat

def halfT (b d n : ℕ) : ℕ := min (b/(d+n)) (b/d-1)
def halfCap (d f t : ℕ) : ℕ := max (d*t) (d+f*t)
def halfK (b d n f : ℕ) : ℕ :=
  let t := halfT b d n
  max (n*t) (b-halfCap d f (t+1))

theorem halfT_pos {b d n : ℕ} (hd : 0 < d) (hn : n ≤ d) (hb : 2*d ≤ b) :
    1 ≤ halfT b d n := by
  have h1 : 1 ≤ b/(d+n) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h2 : 2 ≤ b/d := (Nat.le_div_iff_mul_le hd).2 hb
  exact le_min h1 (by omega)

theorem halfUniform {b f n : ℕ} (hd : 0 < f+n) (hb : 2*(f+n) ≤ b) :
    let d := f+n
    let t := halfT b d n
    n*t + halfCap d f t ≤ b := by
  dsimp only
  let d := f+n
  let t := halfT b d n
  have ht1 : t ≤ b/(d+n) := min_le_left _ _
  have ht2 : t ≤ b/d-1 := min_le_right _ _
  have hq : 2 ≤ b/d := (Nat.le_div_iff_mul_le hd).2 hb
  have h1 := (Nat.le_div_iff_mul_le (show 0 < d+n by omega)).1 ht1
  have h2 := (Nat.le_div_iff_mul_le hd).1 (show t+1 ≤ b/d by omega)
  change n*t + max (d*t) (d+f*t) ≤ b
  rw [← max_add_add_left]
  apply max_le
  · calc _ = t*(d+n) := by ring
         _ ≤ _ := h1
  · calc _ = (t+1)*d := by dsimp only [d]; ring
         _ ≤ _ := h2

theorem halfExtra {b f n : ℕ} (hd : 0 < f+n) :
    let d := f+n
    let t := halfT b d n
    let k₂ := b-halfCap d f (t+1)
    n*t < k₂ → k₂ < n*(t+1) ∧ k₂+halfCap d f (t+1) = b := by
  dsimp only
  let d := f+n
  let t := halfT b d n
  let cap := halfCap d f (t+1)
  let k₂ := b-cap
  change n*t < k₂ → k₂ < n*(t+1) ∧ k₂+cap = b
  intro hk
  have hsum : k₂+cap = b := by dsimp only [k₂] at *; omega
  refine ⟨?_, hsum⟩
  by_contra! hi
  have hfirst : n*(t+1)+cap ≤ b := by omega
  have h1 : (t+1)*(d+n) ≤ b := by
    have H : d*(t+1) ≤ cap := le_max_left _ _
    calc _ = n*(t+1)+d*(t+1) := by ring
         _ ≤ _ := by omega
  have h2 : (t+2)*d ≤ b := by
    have H : d+f*(t+1) ≤ cap := le_max_right _ _
    calc _ = n*(t+1)+(d+f*(t+1)) := by dsimp only [d]; ring
         _ ≤ _ := by omega
  have hq1 := (Nat.le_div_iff_mul_le (show 0 < d+n by omega)).2 h1
  have hq2 : t+2 ≤ b/d := (Nat.le_div_iff_mul_le (show 0<d by exact hd)).2 h2
  have hcontr : t+1 ≤ t := le_min hq1 (Nat.le_sub_of_add_le hq2)
  omega

theorem halfHighAlpha {a b c : ℕ} (hs : Strict a b c) (ha : 13 ≤ a)
    (hE : deficit a b c ≤ b + b/2) (hb : 42 ≤ b) :
    (838/1000 : ℚ) ≤ 1-(L a b : ℚ)/(c : ℚ) := by
  let e := deficit a b c
  let r := expected a b c
  let l := L a b
  have hl : 0 < l := by
    change 0 < a+b-2
    omega
  have hden : 0 < l+c := by omega
  have hr : r ≤ a*b := by
    have hEq : r = (a*b*c ⌈/⌉ (l+c)) := by
      unfold r expected
      congr 1
      change a+b+c-2 = a+b-2+c
      omega
    rw [hEq, _root_.ceilDiv_le_iff_le_mul hden, Nat.mul_comm (l+c)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hre : r+e=a*b := by
    have he : e=a*b-r := rfl
    omega
  have hbound : r*l<c*e+l+c := LowDeficit.ThirdReducedTail.expected_remainder_strict hs
  have hround : (a*b)*l < (e+1)*(l+c) := by
    calc
      _ = r*l+e*l := by rw [← hre]; ring
      _ < (c*e+l+c)+e*l := Nat.add_lt_add_right hbound _
      _ = _ := by ring
  have hE' : 8*(e+1) < a*b := by
    have H : 13*b ≤ a*b := Nat.mul_le_mul_right b ha
    change e ≤ b+b/2 at hE
    omega
  have h7 : 7*l<c := by
    have H : (e+1)*(8*l) < (e+1)*(l+c) := by
      calc
        _ = (8*(e+1))*l := by ring
        _ < (a*b)*l := Nat.mul_lt_mul_of_pos_right hE' hl
        _ < _ := hround
    have h8 := Nat.lt_of_mul_lt_mul_left H
    omega
  have hc : (0:ℚ) < (c:ℚ) := by exact_mod_cast (show 0<c by omega)
  have h7' : 7*(l:ℚ) < (c:ℚ) := by exact_mod_cast h7
  have hh : (l:ℚ)/(c:ℚ) ≤ 1/7 := (div_le_iff₀ hc).2 (by linarith)
  change (838/1000:ℚ) ≤ 1-(l:ℚ)/(c:ℚ)
  linarith

#print axioms halfT_pos
#print axioms halfUniform
#print axioms halfExtra
#print axioms halfHighAlpha
end RectangularH3.SharedSpine
