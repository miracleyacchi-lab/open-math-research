import CoreFanContactWidth284
import CoreFanContactTensor286
import Mathlib.Tactic.LinearCombination

/-! The zero-loss weighted contact flag bound gives the second small-contact
scalar inequality. Keep the slack and off-diagonal width until this step. -/

namespace RectangularH3.FortyEight.SmallWide

theorem fan_contact_zero_loss_compare356
    {g H w m r c nu sigma p pZ E d dP : ℝ}
    (hpZ : pZ = g+w) (hE : E = pZ+H) (hbranch : p=c ∨ p=pZ)
    (hlower : g*H+g*m≤d) (hupper : d+p*H≤dP+pZ*H)
    (hactual : dP+nu+sigma+(c-p)*(E-p)=r*m) :
    g*m + (c-w)*H + nu + sigma ≤ r*m := by
  rcases hbranch with hp | hp
  · subst p
    rw [hpZ] at hupper
    nlinarith only [hlower,hupper,hactual]
  · rw [hp, hE] at hactual
    rw [hp, hpZ] at hupper
    rw [hpZ] at hactual
    nlinarith only [hlower,hupper,hactual]

theorem fan_contact_exact_small356
    {l c E r w g H m j nu sigma : ℝ}
    (hl : 0<l) (hc : l<c) (hw : 0<w) (hE : l<E)
    (hRank : c*(E/l)≤r) (hSum : w+g≤E)
    (hj : 0≤j) (hnu : 0≤nu)
    (hWidth : m+w+j=l) (hFlag : E=w+g+H) (hSlack : r*l=c*E+sigma)
    (hZeroLoss : g*m+(c-w)*H+nu+sigma≤r*m) :
    E/l-1-g/w ≤ m/(c-l) := by
  have hQL : (E/l)*l = E := div_mul_cancel₀ _ hl.ne'
  have hrE : (c-l)*(E/l) ≤ r-E := by
    linarith only [hRank,hQL,
      show (c-l)*(E/l)=c*(E/l)-(E/l)*l by ring]
  have hEr : E≤r := by
    have hp : 0≤(c-l)*(E/l) := mul_nonneg (sub_nonneg.mpr hc.le)
      (div_nonneg (hl.trans hE).le hl.le)
    linarith only [hp,hrE]
  have hjR : 0≤j*(r-(w+g)) := mul_nonneg hj (sub_nonneg.mpr (hSum.trans hEr))
  have hcalc :
      (r-E-m)*w+(r-(w+g))*j+nu-(c-l)*(w+g) =
      g*m+(c-w)*H+nu+sigma-r*m := by
    linear_combination r*hWidth + (c-w)*hFlag + hSlack -
      (w+g)*hWidth
  have hineq : (r-E-m)*w≤(c-l)*(w+g) := by
    nlinarith only [hcalc,hZeroLoss,hjR,hnu]
  have hbound := mul_le_mul_of_nonneg_right hrE hw.le
  have hd : 0<c-l := sub_pos.mpr hc
  apply (le_div_iff₀ hd).2
  apply (mul_le_mul_iff_right₀ hw).1
  have hdiv : (g/w)*w=g := div_mul_cancel₀ _ hw.ne'
  nlinarith only [hbound,hineq,hdiv,
    show (E/l-1-g/w)*(c-l)*w =
      (c-l)*(E/l)*w - (c-l)*w - (c-l)*((g/w)*w) by ring,
    show (c-l)*((g/w)*w) = (c-l)*g by rw [hdiv]]

/-- Both scalar estimates are read from the same contact tensor dimensions.
The two lower bounds are the basic and zero-loss contact-filtration outputs. -/
theorem fan_low_fee_of_contact_ranks356
    {a b c w g k H m j nu sigma p d dP : ℕ}
    (ha : 13≤a) (hc : L a b<c) (hE : L a b<deficit a b c)
    (hw : 0<w) (hwl : w<L a b) (hnu : 0<nu)
    (hWidth : m+w+j=L a b) (hFlag : deficit a b c=w+g+H)
    (hSlack : expected a b c*L a b=c*deficit a b c+sigma)
    (hBranch : p=c ∨ p=w+g)
    (hBasic : g*H+w*m≤d) (hExact : g*H+g*m≤d)
    (hUpper : d+p*H≤dP+(w+g)*H)
    (hActual : dP+nu+sigma+(c-p)*(deficit a b c-p)=expected a b c*m)
    (hpC : p≤c) (hpE : p≤deficit a b c)
    (hk : (k:ℝ)=((⌈(deficit a b c:ℝ)/L a b +
        max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2) :
    0<g ∧ coreFanFee276 a b c w g (k*(L a b-w)*g) := by
  let l : ℝ := L a b
  let E : ℝ := deficit a b c
  let r : ℝ := expected a b c
  let pZ : ℝ := (w:ℝ)+g
  have hpZ : pZ = (g:ℝ)+w := by dsimp [pZ]; ring
  have hER : E=pZ+H := by dsimp [E,pZ]; exact_mod_cast hFlag
  have hFR : E=(w:ℝ)+g+H := hER
  have hBC : (p:ℝ)=c ∨ (p:ℝ)=pZ := by
    rcases hBranch with h | h
    · left; exact_mod_cast h
    · right; dsimp [pZ]; exact_mod_cast h
  have hBR : (g:ℝ)*H+(w:ℝ)*m≤d := by exact_mod_cast hBasic
  have hXR : (g:ℝ)*H+(g:ℝ)*m≤d := by exact_mod_cast hExact
  have hUR : (d:ℝ)+p*H≤dP+pZ*H := by dsimp [pZ]; exact_mod_cast hUpper
  have hAR : (dP:ℝ)+nu+sigma+((c:ℝ)-p)*(E-p)=r*m := by
    dsimp [E,r]
    rw [← Nat.cast_sub hpC, ← Nat.cast_sub hpE]
    exact_mod_cast hActual
  have hB := fan_contact_tensor_full_compare286 hpZ hER hBC hBR hUR hAR
  have hX := fan_contact_zero_loss_compare356 hpZ hER hBC hXR hUR hAR
  have hl : 0<l := by dsimp [l]; exact_mod_cast (show 0<L a b by omega)
  have hcR : l<c := by dsimp [l]; exact_mod_cast hc
  have hwR : (0:ℝ)<w := by exact_mod_cast hw
  have hwLR : (w:ℝ)<l := by dsimp [l]; exact_mod_cast hwl
  have hER' : l<E := by dsimp [l,E]; exact_mod_cast hE
  have hRank : (c:ℝ)*(E/l)≤r := coreFan_expected_charge_rank206 ha
  have hSR : r*l=c*E+sigma := by dsimp [r,l,E]; exact_mod_cast hSlack
  have hWR : (m:ℝ)+w+j=l := by dsimp [l]; exact_mod_cast hWidth
  have hGR : (g:ℝ)=E-H-w := by linarith only [hFR]
  have hJR : (0:ℝ)≤j := Nat.cast_nonneg j
  have hNuR : (0:ℝ)<nu := by exact_mod_cast hnu
  obtain ⟨hgR,hBasicR⟩ :=
    coreFan_contact_width284 hl hcR hwR hwLR hER'
      (by simpa only [mul_div_assoc] using hRank) hJR hNuR hSR
      (by linarith only [hWR]) hGR hB
  have hExactR := fan_contact_exact_small356 hl hcR hwR hER' hRank
    (by linarith only [hFR, (show (0:ℝ)≤H from Nat.cast_nonneg H)]) hJR hNuR.le hWR hFR hSR hX
  have hg : 0<g := by exact_mod_cast hgR
  exact ⟨hg, coreFan_low_fee279 hw hwl hg hc hk m
    (by linarith only [hWR,hJR]) hBasicR hExactR⟩

#print axioms fan_contact_zero_loss_compare356
#print axioms fan_contact_exact_small356
#print axioms fan_low_fee_of_contact_ranks356

end RectangularH3.FortyEight.SmallWide
