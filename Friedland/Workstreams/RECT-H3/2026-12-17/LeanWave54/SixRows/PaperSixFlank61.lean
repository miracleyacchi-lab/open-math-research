import KitGrid57
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
variable {b c : ℕ}

theorem lower_flank_rank (hb : 71807≤b) (hc : 2*b≤c+326) :
    4*b≤expected 6 b c+222 := by
  have hR : 6*b*c ≤ (b+c+4)*expected 6 b c := by
    unfold expected
    rw [show 6+b+c-2=b+c+4 by omega]
    exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<b+c+4)).mp le_rfl
  by_contra! hn
  have hR' : expected 6 b c+223≤4*b := by omega
  nlinarith only [hR,Nat.mul_le_mul_left (b+c+4) hR',
    Nat.mul_le_mul_left (2*b+223) hc,hb]

theorem six_paper_lower_flank (hs : Strict 6 b c) (hb : 71807≤b)
    (hc : c<2*b) (ht : b-330≤c-L 6 b) :
    GridSpan 6 b c (expected 6 b c) := by
  have hC : 2*b≤c+326 := by unfold L at ht;omega
  have hr := lower_flank_rank hb hC
  have hR : expected 6 b c≤4*b := by
    unfold expected
    rw [show 6+b+c-2=b+c+4 by omega]
    apply (_root_.ceilDiv_le_iff_le_mul (by omega : 0<b+c+4)).mpr
    nlinarith only [Nat.mul_le_mul_left (2*b) hc.le,hb]
  let j : ℤ := (deficit 6 b c : ℤ)-2*b
  have hj : 0≤j ∧ j≤222 := by unfold j deficit;omega
  have hb' : (71807:ℤ)≤b := by omega
  have hP : 0≤j*(222-j) := mul_nonneg hj.1 (by omega)
  apply signed_grid (j:=j) hs
  · refine ⟨.inl (by omega),?_,by omega⟩
    nlinarith only [hP,hj.2,hb']
  unfold j
  omega

#print axioms lower_flank_rank
#print axioms six_paper_lower_flank
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
