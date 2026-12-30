import FA2039a13b13r97n12k8Paid
import Repeat
open RectangularH3 FACombo
namespace FA2039a13b13c32r97Paid
theorem grid : GridSpan 13 13 32 97 := by
  apply plan [(12,8),(12,8),(12,8),(12,8),(12,8),(12,8),(12,8),(12,8),(1,1)] (by decide) (by decide)
  intro z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact FA2039a13b13r97n12k8.paid
  · exact pad (by decide)
#print axioms grid
end FA2039a13b13c32r97Paid
