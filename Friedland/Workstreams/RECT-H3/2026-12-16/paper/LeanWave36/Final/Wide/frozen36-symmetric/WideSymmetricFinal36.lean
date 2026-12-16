import WideSymmetric36
import WideHalfThird35
import WideHeight34

/-! Lift the supplementary harmonic seed, then convert it through
the actual three-axis realization into the bounded integer grid. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c h w e q p A W k : ℕ}

theorem lifted_transposed (H : Strict a b c) (hq : 0<q) (hqa : q≤a)
    (hp : q≤p) (hD : q+p≤q*A) (hw : W≤b) (hW : q≤W) (hd : q+p≤W*q)
    (ha : 2≤A) (hk : a=A+q*k)
    (seed : ∃ y : ℕ, (q*A-p)*W=p*(A-2)+q*(p+y) ∧ NatRealized A q W p 0 y 0)
    (hc : q∣c) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  let D := W*q-p
  have hj : D+p=W*q := Nat.sub_add_cancel (by omega)
  obtain ⟨y,he,g⟩ := seed
  have G := raise_height hq hW hp hj (by omega) g k
  have J := lifted_cost ha (by omega) hj he k
  rw [←hk] at G J
  have hl := Nat.mul_le_mul_left q (show A≤a by omega)
  exact transposed_anchor H hq hqa hp (by omega) hw J G hc hr

theorem symmetric_budget (he : 2≤e) (h w : ℕ) :
    (h+w+1)+(h+1)*(w+1)≤(h+w+1)*(e*h+2) := by
  have h₁ := Nat.mul_le_mul_right h he
  have h₂ := Nat.mul_le_mul_left (h+1) (show w+1≤h+w+1 by omega)
  calc
    _ ≤ (h+w+1)+(h+1)*(h+w+1) := Nat.add_le_add_left h₂ _
    _ = (h+w+1)*(h+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Infinite chart for rates (h+1)(w+1)/(h+w+1). In particular h=w
is allowed and both the denominator and the rate are unbounded. -/
theorem symmetric_rate (H : Strict a b c) (he : 2≤e) (hm : h≤w)
    (hqa : h+w+1≤a) (hk : a=e*h+2+(h+w+1)*k) (hw : e*(w+1)≤b)
    (hc : h+w+1∣c)
    (hr : (h+w+1)*expected a b c=(h+1)*(w+1)*c) :
    GridSpan a b c (expected a b c) := by
  have hp : h+w+1≤(h+1)*(w+1) := by
    rw [show (h+1)*(w+1)=h+w+1+h*w by ring]
    omega
  have hW : h+w+1≤e*(w+1) := by
    have := Nat.mul_le_mul_right (w+1) he
    omega
  have hd : (h+w+1)+(h+1)*(w+1)≤e*(w+1)*(h+w+1) := by
    have h₁ := symmetric_budget he w h
    rw [Nat.add_comm w h,Nat.mul_comm (w+1) (h+1)] at h₁
    rw [Nat.mul_comm (e*(w+1))]
    exact h₁.trans (Nat.mul_le_mul_left _ (by rw [Nat.mul_succ];omega))
  exact lifted_transposed H (by omega) hqa hp (symmetric_budget he h w)
    hw hW hd (by omega) hk (symmetric_seed he h w) hc hr

/-- On the equal-poles locus the only density condition is the
single equation below: no width threshold, height progression or
extra divisibility assumption is needed. -/
theorem square_rate (H : Strict (2*h+2) b c)
    (hr : (h+h+1)*expected (2*h+2) b c=(h+1)*(h+1)*c) :
    GridSpan (2*h+2) b c (expected (2*h+2) b c) := by
  have hd : h+h+1∣c := by
    have ex : 4*((h+1)*(h+1)*c) =
        (h+h+1)*((h+h+3)*c)+c := by ring
    rw [←hr,Nat.mul_left_comm 4 (h+h+1)] at ex
    refine ⟨4*expected (2*h+2) b c-(h+h+3)*c,?_⟩
    rw [Nat.mul_sub,ex,Nat.add_sub_cancel_left]
  have hb := H.ordered₁
  exact symmetric_rate (k:=0) H (le_refl 2) le_rfl (by omega) (by simp)
    (by omega) hd hr

#print axioms lifted_transposed
#print axioms symmetric_budget
#print axioms symmetric_rate
#print axioms square_rate
end RectangularH3.Wide29
