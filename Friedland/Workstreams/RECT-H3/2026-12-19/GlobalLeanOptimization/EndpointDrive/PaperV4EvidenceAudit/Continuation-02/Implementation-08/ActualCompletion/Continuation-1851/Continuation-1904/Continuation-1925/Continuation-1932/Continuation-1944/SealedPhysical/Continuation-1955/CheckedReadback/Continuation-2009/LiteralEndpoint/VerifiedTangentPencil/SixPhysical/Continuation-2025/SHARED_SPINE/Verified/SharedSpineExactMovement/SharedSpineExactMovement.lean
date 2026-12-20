import SharedSpineContactCharge

namespace RectangularH3.SharedSpine

/-- LIFTS.md exact dimension identity with the replacement
sum F_i⊗J_i = sum P_i⊗J_i from PROOF.md, plus the same-record
lower bound from EFFECTIVE_OUTER §1. Use the additive identity to
avoid all ambiguity from truncated subtraction. -/
theorem proper_movement_of_contact_dimensions
    (L c f r p w m s H ν σ contactDim : ℚ)
    (hL : 0 < L) (hmL : m ≤ L) (hν : 0 < ν) (hσ : 0 ≤ σ)
    (hwidth : p = w+s)
    (hslack : r*L = c*(L+f)+σ)
    (hcontact : r*m = ν+σ+(c-p)*H+contactDim)
    (hlower : s*H+w*m ≤ contactDim) :
    (c-w)*(H-m) < c*(f/L)*m := by
  have hmove : (c-w)*(H-m) < (r-c)*m-σ := by
    rw [hwidth] at hcontact
    nlinarith only [hcontact, hlower, hν]
  have hscale : (r-c)*L = c*f+σ := by nlinarith only [hslack]
  have hside : (r-c)*m-σ ≤ c*(f/L)*m := by
    apply (mul_le_mul_iff_left₀ hL).1
    have hf : f/L*L=f := div_mul_cancel₀ f hL.ne'
    have hprod : σ*m ≤ σ*L := mul_le_mul_of_nonneg_left hmL hσ
    calc
      _ = ((r-c)*L)*m-σ*L := by ring
      _ = (c*f+σ)*m-σ*L := by rw [hscale]
      _ ≤ (c*f)*m := by nlinarith only [hprod]
      _ = _ := by
        calc
          _ = c*(f/L*L)*m := by rw [hf]
          _ = _ := by ring
  exact hmove.trans_le hside

/-- Direct SHARED_SPINE formula (4) from the literal cardinalities of the
proper-support identity and the proper-support flag count. A geometric
solver must still supply the three same-record premises hcontact,
hlower, and hSchubert; this theorem supplies no genericity claim. -/
theorem formula4_of_contact_dimensions
    (L c f r p w m j s H ν σ contactDim k : ℚ)
    (hL : 0 < L) (hLc : L < c) (hf : 0 < f) (hfL : f ≤ L)
    (hw : 0 < w) (hm : 0 < m) (hj : 0 ≤ j)
    (hH : m ≤ H) (hk : 0 ≤ k)
    (hν : 0 < ν) (hσ : 0 ≤ σ)
    (hrel : m+j = L-w) (hp : p=L+f-H) (hw' : p=w+s)
    (hslack : r*L = c*(L+f)+σ)
    (hcontact : r*m = ν+σ+(c-p)*H+contactDim)
    (hlower : s*H+w*m ≤ contactDim)
    (hSchubert : k*(m+j)*s ≤ p*H) :
    k*(f/L) < (1+f/L)*(1/(1-L/c)+f/L) := by
  have hmL : m ≤ L := by linarith only [hrel,hj,hw]
  have hs : s = L+f-H-w := by linarith only [hp,hw']
  have hmove := proper_movement_of_contact_dimensions L c f r p w m s H ν σ contactDim
    hL hmL hν hσ hw' hslack hcontact hlower
  exact exact_contact_to_charge L c f w m j s H k hL hLc hf hfL hw hm hj
    hH hk hrel hs hmove (hw' ▸ hSchubert)

#print axioms proper_movement_of_contact_dimensions
#print axioms formula4_of_contact_dimensions
end RectangularH3.SharedSpine
