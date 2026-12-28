import Seam647
namespace RectangularH3.Upper.Ridge
open Link Shared97 Paper89 Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 128000

/-- This example only tests two sufficient conditions. It makes no claim of non-hit
    in the official scope, nor of failure of GridSpan. -/
theorem gap648 :
    expected 48 48 289=1739 ∧ deficit 48 48 289=565 ∧ ¬done 48 48 289 ∧
    hyp6 48 48 289 1739 94 565 1 1 ∧ ¬extra635 48 48 289 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold hyp6
    dsimp only
    decide +kernel
  rintro ⟨j,h,t⟩
  have jb : j*j-47≤47:=h.2.2.2.2.2.1
  have j9 : j≤9:=by
    by_contra! bad
    have w:=Nat.mul_le_mul (show 10≤j by omega) (show 10≤j by omega)
    omega
  have jk : 6≤j+1:=t.1
  rcases (show j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · have v:=t.2.2.2.2.2.2.2.2 ⟨43,by decide⟩
    exact absurd v (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
#print axioms gap648
end RectangularH3.Upper.Ridge
