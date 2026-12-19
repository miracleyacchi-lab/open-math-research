import CoreFanContactBounds279

/-! Extract the actual contact-width lower bound from the charged
tensor-rank comparison, keeping the positive corank and the exact
integer-rank slack. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_contact_width284
    {l c E r w H m g j nu sigma : ℝ}
    (hl : 0<l) (hc : l<c) (hw : 0<w) (hwl : w<l)
    (hE : l<E) (hr : c*E/l≤r)
    (hJ : 0≤j) (hNu : 0<nu)
    (hSL : r*l=c*E+sigma)
    (hm : m=l-w-j)
    (hg : g=E-H-w)
    (hContact : (c-w)*H≤(r-w)*m-nu-sigma) :
    0<g ∧ (E/l-1)*(c-l)*w≤(c-w)*g := by
  have hd : 0<c-l := sub_pos.mpr hc
  have hCW : 0<c-w := sub_pos.mpr (hwl.trans hc)
  have hQ : 1<E/l := (lt_div_iff₀ hl).2 (by simpa using hE)
  have hCR : c ≤ r := by
    have hcp : 0<c := hl.trans hc
    have hh : c≤c*E/l := (le_div_iff₀ hl).2
      (mul_le_mul_of_nonneg_left hE.le hcp.le)
    exact hh.trans hr
  have hrw : 0≤r-w := by linarith
  have he : (E/l-1)*(c-l) ≤ r-E-(c-l) := by
    have hil : (E/l)*l=E := div_mul_cancel₀ _ hl.ne'
    have hcE : c*(E/l)=c*E/l := by ring
    rw [← hcE] at hr
    linarith only [hr,hil,
      show (E/l-1)*(c-l)=c*(E/l)-(E/l)*l-(c-l) by ring]
  have hRaw : (r-E-(c-l))*w+(r-w)*j+nu ≤ (c-w)*g := by
    rw [hm] at hContact
    rw [hg]
    nlinarith only [hContact,hSL]
  have hBound : (E/l-1)*(c-l)*w ≤ (c-w)*g :=
    (mul_le_mul_of_nonneg_right he hw.le).trans
      ((le_add_of_nonneg_right (mul_nonneg hrw hJ)).trans
        ((le_add_of_nonneg_right hNu.le).trans hRaw))
  have hPos : 0<(E/l-1)*(c-l)*w := mul_pos (mul_pos (sub_pos.mpr hQ) hd) hw
  exact ⟨pos_of_mul_pos_right (hPos.trans_le hBound) hCW.le,hBound⟩

#print axioms coreFan_contact_width284
end RectangularH3.FortyEight.SmallWide
