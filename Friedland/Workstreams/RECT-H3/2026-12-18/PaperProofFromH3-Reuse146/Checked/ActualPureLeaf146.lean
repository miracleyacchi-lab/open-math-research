import ActualPureCanonical145
import FortyEightSelectedRawLeaf143

namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section

/-- Exact a=49 pure leaf elimination from the two leaf-specific analytic
estimates on the actual Hessian profile. No abstract incidence witness,
selected-label data, or dimension-normalization inequalities are assumed. -/
theorem actualPureLeafZero146 {b c m H : ℕ} (h : Strict 49 b c)
    (hblo : (35/2:ℝ)*49≤b) (hbhi : (b:ℝ)≤18*49) (hlong : L 49 b<c)
    (hs : deficit 49 b c/L 49 b=3) (hE3 : 3*b≤deficit 49 b c)
    (T : ConormalWord133 (expected 49 b c) 49 b c)
    (hT : ∀ z g, eval (z ∘ markAction 49 b c g) ∘ T = eval z ∘ T)
    (hm0 : 0<m) (hm : (m:ℝ)≤49*mixedLeafZero_M143)
    (hH : (H:ℝ)≤mixedLeafZero_h143*m)
    (hD : Contact.Generic (fun z => ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m))
    (hJ : Contact.Generic (fun z => finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    False := by
  let r := expected 49 b c
  have hr : 49 ≤ r := h.ordered₁.trans (strict_long_second_axis_room133 h hlong)
  let N := r-49
  let ρ := ⌈(49-mixedLeafZero_h143)*(m:ℝ)⌉₊
  have hN : N+49 = r := Nat.sub_add_cancel hr
  obtain ⟨hb,_,_,hNlo,_⟩ := mixedLeafZero_raw_dimensions143 h hblo hbhi hs hE3 hN
  obtain ⟨hd,hρ,hρN,hsize⟩ := mixedLeafZero_packet_room143 hb hm0 hm hH (rfl : ρ=_) hNlo
  let f := prefixLabels145 hr
  let out := outsideLabels145 hr
  have hg := actualPureIncidence145 h hlong T hT f out (actualCanonicalCover145 hr)
    (le_rfl : 49≤49) (show 49+m≤b by omega) hρ hρN hsize
    (hD.mono (fun _ hh i => (hh (f i)).ge)) hJ
  have hP : 49+b-2=b+47 := by omega
  have hn := no_actual_selected_raw_leaf143 (I := Unit) h hblo hbhi hlong hs hE3
    (fun _ => m) (fun _ => H) (fun _ => N) (fun _ => ρ)
    (fun _ => (H+ρ)*(b+47)) (fun _ => out)
    (fun _ _ _ => ⟨hm,hH,rfl,hN,le_rfl⟩)
  exact hn (hg.mono (fun z hx => ⟨(),by simpa only [hP] using hx⟩))

#print axioms actualPureLeafZero146
end
end RectangularH3.FortyEight.Mixed
