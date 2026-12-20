import G29FullPair1011FullLift

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section

theorem actualRows_allowed (P : ListOf 608 75)
    (h18 : P 18=axis 10) (h27 : P 27=axis 11) (h66 : P 66=axis 10+axis 11)
    (j : Column) : WideBlockAllowed owner P exp01 (actualRows j) := by
  rcases j with (o|s)|(p|p)
  · exact ordinary_allowed P h18 h27 o.1 o.2
  · exact shared_allowed P h66 s
  · exact armX_allowed P p.1 p.2.1 p.2.2
  · exact armY_allowed P p.1 p.2.1 p.2.2

theorem axis_side_support (s : Fin 2) (k : Fin 75) (h : classify k ≠ (5 : Fin 38)) :
    axis (axisOfSide s) k = 0 := by
  have hs : classify (axisOfSide s)=5 := by
    apply Fin.ext
    change (s.val+10)/2=5
    have := s.isLt
    omega
  have hn : axisOfSide s≠k := fun he => h (he ▸ hs)
  simp [axis,hn]

theorem actualRows_support (j : Column) (k : Fin 75) (h : classify k ≠ (5 : Fin 38)) :
    (actualRows j).2 k=0 := by
  rcases j with (o|s)|(p|p)
  · exact axis_side_support o.1 k h
  · change (axis 10 + axis 11 : Coords 75) k = 0
    change axis (axisOfSide 0) k + axis (axisOfSide 1) k = 0
    rw [axis_side_support 0 k h,axis_side_support 1 k h,add_zero]
  · exact axis_side_support p.1 k h
  · exact axis_side_support p.1 k h

theorem block1011_endpoint (P : ListOf 608 75)
    (h18 : P 18=axis 10) (h27 : P 27=axis 11) (h66 : P 66=axis 10+axis 11) :
    (∀ j, WideBlockAllowed owner P exp01 (actualRows j)) ∧
    (∀ j k, classify k ≠ (5 : Fin 38) → (actualRows j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (5 : Fin 38) actualRows x y).mulVec :=
  ⟨actualRows_allowed P h18 h27 h66,actualRows_support,
   witnessX,witnessY,block1011_surjective⟩

#print axioms block1011_endpoint
end
end RectangularH3.External.G29.FullPair1011
