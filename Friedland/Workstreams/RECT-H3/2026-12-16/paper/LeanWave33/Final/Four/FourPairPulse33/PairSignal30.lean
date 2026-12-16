import PairMarker30

/-! Prescribe a single monomial in an individual block. Any spillover
from the long pulse is a *constant*, and a single short-pulse subtraction
kills it. This realizes all prescribed polynomials with one shared scale. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
variable {k l m D δ : ℕ} (H : PairData k l m D δ)

def pulseA (i : Fin D) (s : H.Seat) (z : ℂ) :=
  pulse (m/l+3) (H.marker i) s.val z

def pulseB (i : Fin D) (s : H.Seat) (z : ℂ) :=
  pulse 3 (H.marker i) s.val z

theorem earlier {j i : Fin D} (h : j < i) :
    (H.marker j).val + (m/l+1) ≤ (H.marker i).val := by
  have h_aux0 := H.gap_marker h
  have h_aux1 := H.step_size i.val
  rw [marker_val,marker_val]
  unfold lead first at *
  omega

theorem sep {j i : Fin D} (h : j < i) :
    (H.marker j).val + 3 ≤ (H.marker i).val := by
  have h_aux2 := H.gap_marker h
  have h_aux3 := H.first_incr i.val
  rw [marker_val,marker_val]
  omega

/-- A retained slot exactly w positions before marker j. -/
def slot (j : Fin D) (w : ℕ) (hw : 0<w) (hu : w+offset m l j.val≤m/l+1) : H.Seat :=
  let s : Fin (m-δ) := ⟨(H.marker j).val-w,by have h_aux4 := (H.marker j).isLt;omega⟩
  ⟨s,by
    rintro ⟨i,h⟩
    have he : lead m l D δ i.val = lead m l D δ j.val-w := congrArg Fin.val h
    have hj := H.first_incr j.val
    have hg := H.lead_big j
    rcases lt_trichotomy i j with hi|hi|hi
    · have h_aux5 := H.gap_marker hi
      omega
    · subst i
      omega
    · have h_aux6 := H.gap_marker hi
      have h_aux7 := H.first_incr i.val
      omega⟩

theorem slot_dist (j : Fin D) (w : ℕ) (hw : 0<w) (hu : w+offset m l j.val≤m/l+1) :
    (H.slot j w hw hu).val.val+w=(H.marker j).val := by
  change (H.marker j).val-w+w=(H.marker j).val
  rw [H.marker_val]
  have h_aux8 := H.lead_big j
  omega

include H in
theorem slot2 (j : Fin D) : 2+offset m l j.val≤m/l+1 := by
  have h_aux9 := H.first_incr j.val
  omega

theorem slotA (i j : Fin D) (w : ℕ) (hw : 0<w)
    (hu : w+offset m l j.val≤m/l+1) (z : ℂ) :
    H.pulseA i (H.slot j w hw hu) z =
    if i=j then z^(m/l+2-w) else H.pulseA i (H.slot j w hw hu) 0 := by
  have he := H.slot_dist j w hw hu
  by_cases h : i=j
  · subst i
    rw [if_pos rfl,pulseA,pulse,if_pos (by omega)]
    congr 1
    omega
  rw [if_neg h,pulseA,pulseA,pulse,pulse]
  split
  · rcases lt_or_gt_of_ne h with hi|hi
    · have hh := H.gap_marker hi
      have hf := H.first_incr j.val
      simp only [marker_val] at *
      omega
    · have hh := H.earlier hi
      have hzero :
          m/l + 3 - 1 - ((H.marker i).val-(H.slot j w hw hu).val.val)=0 := by omega
      rw [hzero,pow_zero,pow_zero]
  · rfl

theorem slotB (i j : Fin D) (w : ℕ) (hw : 0<w)
    (hu : w≤2) (z : ℂ) :
    H.pulseB i (H.slot j w hw (by have h_aux10 := H.slot2 j;omega)) z =
    if i=j then z^(2-w) else 0 := by
  have hw' : w+offset m l j.val≤m/l+1 := by have h_aux11 := H.slot2 j;omega
  have he := H.slot_dist j w hw hw'
  by_cases h : i=j
  · subst i
    rw [if_pos rfl,pulseB,pulse,if_pos (by omega)]
    congr 1
    omega
  rw [if_neg h,pulseB,pulse,if_neg]
  rcases lt_or_gt_of_ne h with hi|hi
  · have h_aux12 := H.sep hi
    omega
  · have h_aux13 := H.sep hi
    omega

#print axioms earlier
#print axioms sep
#print axioms slotA
#print axioms slotB
end
end RectangularH3.Four.Bins.PairData
