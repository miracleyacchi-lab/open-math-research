import G29FullPair1011Endpoint

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section

def localRoster (i : Fin 608) : Coords 75 :=
  if i=18 then axis 10 else if i=27 then axis 11 else
    if i=66 then axis 10+axis 11 else 0

theorem localRoster18 : localRoster 18=axis 10 := by simp [localRoster]
theorem localRoster27 : localRoster 27=axis 11 := by
  have h : (27 : Fin 608) ≠ 18 := by decide
  simp [localRoster,h]
theorem localRoster66 : localRoster 66=axis 10+axis 11 := by
  have h : (66 : Fin 608) ≠ 18 := by decide
  have h' : (66 : Fin 608) ≠ 27 := by decide
  simp [localRoster,h,h']

theorem block1011_local_endpoint :
    (∀ j, WideBlockAllowed owner localRoster exp01 (actualRows j)) ∧
    (∀ j k, classify k ≠ (5 : Fin 38) → (actualRows j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (5 : Fin 38) actualRows x y).mulVec :=
  block1011_endpoint localRoster localRoster18 localRoster27 localRoster66

#print axioms block1011_local_endpoint
end
end RectangularH3.External.G29.FullPair1011
