import Extra891_0
import CircularBridge
namespace RectangularH3.Upper.Ridge.Fine
open Ring870
set_option Elab.async false
set_option maxHeartbeats 540000000
set_option maxRecDepth 166000
set_option exponentiation.threshold 32000000
def hits892 : List (ℕ×ℕ×ℕ) := [(50,55,178),(59,59,227)]
theorem all892 : ∀ x∈hits892,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits892,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact CircularBridge.fromCheck (s:=1) (z:=d50_55_178) k50_55_178
  · exact CircularBridge.fromCheck (s:=53) (z:=d59_59_227) k59_59_227
#print axioms all892
end RectangularH3.Upper.Ridge.Fine
