import Pencil719Normalized1338
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.PaperPencil

/-- V24 7.19 in the original variables, with all denominators cleared.
w=p-g.  The three hK inequalities exactly express K≥max(E²/(dL),
Er/(min(d,L)(r-E))) for d=E-L>0.  This is the numerical contradiction
consumed by the physical contact/record estimate (40). -/
theorem pencil719_original1338 (L E r c p g D0 K : ℚ)
    (hL : 0<L) (hE : L<E) (hr : E<r)
    (hp : 0<p) (hpc : p≤c) (hpE : p<E)
    (hw0 : 0≤p-g) (hwL : p-g<L) (hg : 0<g)
    (hce : c*E≤r*L) (hK : 0<K)
    (hK1 : E^2≤K*(E-L)*L)
    (hK2 : E*r≤K*L*(r-E))
    (hK3 : E*r≤K*(E-L)*(r-E))
    (hD0 : 0≤D0) (hD1 : 1+r*(p-g)-c*p≤D0)
    (hD2 : D0≤p*(E-L-g))
    (hbad : D0+K*(L-(p-g))*g≤p*(E-p)) : False := by
  have hE0 : 0<E := hL.trans hE
  have hr0 : 0<r := hE0.trans hr
  have hE2 : 0<E^2 := pow_pos hE0 _
  have hE3 : 0<E^3 := pow_pos hE0 _
  have hEL : 0<E*L := mul_pos hE0 hL
  apply pencil719_normalized1338 (E/L) (r*L/E^2) (K*L^2/E^2) (1/E^2) ((p-g)/L) (p/E) (D0/E^2)
  · apply (lt_div_iff₀ hL).mpr
    simpa using hE
  · positivity
  · positivity
  · positivity
  · exact div_nonneg hw0 hL.le
  · apply (div_lt_iff₀ hL).mpr
    simpa using hwL
  · exact div_pos hp hE0
  · apply (div_lt_iff₀ hE0).mpr
    simpa using hpE
  · have hpe : p*E≤r*L := (mul_le_mul_of_nonneg_right hpc hE0.le).trans hce
    have heq : p/E = (p*E)/E^2 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    rw [heq]
    exact div_le_div_of_nonneg_right hpe hE2.le
  · have heq : (E/L)*(p/E)-(p-g)/L=g/L := by field_simp [ne_of_gt hL,ne_of_gt hE0]; ring
    rw [heq]
    exact div_pos hg hL
  · have heq : (K*L^2/E^2)*(E/L-1)=K*(E-L)*L/E^2 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    rw [heq]
    apply (le_div_iff₀ hE2).mpr
    simpa using hK1
  · have hU : r*L/E^2 = L*(E*r)/E^3 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    have heq : (K*L^2/E^2)*((E/L)*(r*L/E^2)-1)=L*(K*L*(r-E))/E^3 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    rw [heq,hU]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 hL.le) hE3.le
  · have hU : r*L/E^2 = L*(E*r)/E^3 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    have heq : (K*L^2/E^2)*(E/L-1)*((E/L)*(r*L/E^2)-1)=L*(K*(E-L)*(r-E))/E^3 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    rw [heq,hU]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK3 hL.le) hE3.le
  · positivity
  · have heq : 1/E^2+(r*L/E^2)*((p-g)/L-p/E)=(1+r*(p-g)-(r*L/E)*p)/E^2 := by field_simp [ne_of_gt hL,ne_of_gt hE0]; ring
    rw [heq]
    have hc : c≤r*L/E := (le_div_iff₀ hE0).mpr hce
    have hm := mul_le_mul_of_nonneg_right hc hp.le
    exact div_le_div_of_nonneg_right (by linarith) hE2.le
  · have heq₁ : (E/L)*(D0/E^2)=D0/(E*L) := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    have heq₂ : (p/E)*(E/L-1+(p-g)/L-(E/L)*(p/E))=p*(E-L-g)/(E*L) := by field_simp [ne_of_gt hL,ne_of_gt hE0]; ring
    rw [heq₁,heq₂]
    exact div_le_div_of_nonneg_right hD2 hEL.le
  · have heq₁ : D0/E^2+(K*L^2/E^2)*(1-(p-g)/L)*((E/L)*(p/E)-(p-g)/L)=(D0+K*(L-(p-g))*g)/E^2 := by field_simp [ne_of_gt hL,ne_of_gt hE0]; ring
    have heq₂ : (p/E)*(1-p/E)=p*(E-p)/E^2 := by field_simp [ne_of_gt hL,ne_of_gt hE0]
    rw [heq₁,heq₂]
    exact div_le_div_of_nonneg_right hbad hE2.le

#print axioms pencil719_original1338
end RectangularH3.PaperPencil
