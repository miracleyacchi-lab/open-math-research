import CoreFanExactLowFee356
import CoreFanCriticalContactBudget489

namespace RectangularH3.FortyEight.SmallWide

/-- Feed the two literal contact charges directly into the exact scalar
fee. Deficit, slack, and positive corank are retained; the separate
movement budget is not a hypothesis of this scalar reduction. -/
theorem core_fan_low_fee_from_charges517
    {a b c w g k H m j nu sigma : ℕ}
    (_s : Strict a b c) (ha : 13≤a) (hc : L a b<c) (hE : L a b<deficit a b c)
    (hw : 0<w) (hwl : w<L a b) (hnu : 0<nu)
    (hWidth : m+w+j=L a b) (hFlag : deficit a b c=w+g+H)
    (hSlack : expected a b c*L a b=c*deficit a b c+sigma)
    (hBasic : w*m+nu+sigma+(c-w)*H≤expected a b c*m)
    (hExact : g*m+nu+sigma+(c-w)*H≤expected a b c*m)
    (hk : (k:ℝ)=((⌈(deficit a b c:ℝ)/L a b +
        max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2) :
    0<g ∧ coreFanFee276 a b c w g (k*(L a b-w)*g) := by
  have hwc : w≤c := hwl.le.trans hc.le
  have hL0 : 0<L a b := by omega
  let l : ℝ := L a b
  let E : ℝ := deficit a b c
  let r : ℝ := expected a b c
  have hLr : 0<l := by dsimp [l,E,r]; exact_mod_cast hL0
  have hCr : l<c := by dsimp [l,E,r]; exact_mod_cast hc
  have hEr : l<E := by dsimp [l,E,r]; exact_mod_cast hE
  have hwr : (0:ℝ)<w := by exact_mod_cast hw
  have hwlR : (w:ℝ)<l := by dsimp [l,E,r]; exact_mod_cast hwl
  have hν : (0:ℝ)<nu := by exact_mod_cast hnu
  have hJ : (0:ℝ)≤j := Nat.cast_nonneg j
  have hW : (m:ℝ)+w+j=l := by dsimp [l,E,r]; exact_mod_cast hWidth
  have hF : E=(w:ℝ)+g+H := by dsimp [l,E,r]; exact_mod_cast hFlag
  have hSl : r*l=(c:ℝ)*E+sigma := by dsimp [l,E,r]; exact_mod_cast hSlack
  have hRR : (c:ℝ)*(E/l)≤r := coreFan_expected_charge_rank206 ha
  have hb : (w:ℝ)*m+nu+sigma+((c-w:ℕ):ℝ)*H≤r*m := by dsimp [l,E,r]; exact_mod_cast hBasic
  have he : (g:ℝ)*m+nu+sigma+((c-w:ℕ):ℝ)*H≤r*m := by dsimp [l,E,r]; exact_mod_cast hExact
  rw [Nat.cast_sub hwc] at hb he
  have hb' : ((c:ℝ)-w)*H≤(r-w)*m-nu-sigma := by
    nlinarith only [hb]
  obtain ⟨hg,hBase⟩ := coreFan_contact_width284 hLr hCr hwr hwlR hEr (by simpa only [mul_div_assoc] using hRR) hJ hν hSl
    (by linarith only [hW]) (by linarith only [hF]) hb'
  have hExact' := fan_contact_exact_small356 hLr hCr hwr hEr hRR
    (by linarith only [hF, (show (0:ℝ)≤H from Nat.cast_nonneg H)]) hJ hν.le hW hF hSl
    (by linarith only [he])
  have hgN : 0<g := by exact_mod_cast hg
  exact ⟨hgN,coreFan_low_fee279 hw hwl hgN hc hk m (by linarith only [hW,hJ]) hBase hExact'⟩

#print axioms core_fan_low_fee_from_charges517
end RectangularH3.FortyEight.SmallWide
