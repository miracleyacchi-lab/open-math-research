import R5ActualR192PureCellForwardBound2039
import R5ActualR192PureCellForwardInverse2039
import R5ActualR207PureCellBackwardFromForward2039
namespace FACombo.R5.R5ActualR1922039
theorem cellBackwardBound (i:Fin 273) : cellBackward[i.val]!<273 :=
  (FACombo.R5.literal_inverse_from_forward2039 273 cellForward cellBackward cellForwardBound cellForwardInverse).1 i
theorem cellBackwardInverse (i:Fin 273) : cellForward[cellBackward[i.val]!]! = i.val :=
  (FACombo.R5.literal_inverse_from_forward2039 273 cellForward cellBackward cellForwardBound cellForwardInverse).2 i
#print axioms cellBackwardBound
#print axioms cellBackwardInverse
end FACombo.R5.R5ActualR1922039

