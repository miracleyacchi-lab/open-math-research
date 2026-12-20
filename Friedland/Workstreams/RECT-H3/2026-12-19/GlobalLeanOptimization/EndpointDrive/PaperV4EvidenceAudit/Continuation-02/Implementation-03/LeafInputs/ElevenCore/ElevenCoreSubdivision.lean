import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ElevenCore

/-- The five original width/height block pairs, in the order used
by the literal ordered-block rank tests in ELEVEN §1 / core8.log. -/
def ECoreWidth (i : Fin 5) : ℕ :=
  if i.val=1 ∨ i.val=3 then 3 else if i.val=2 then 2 else 1
def ECoreHeight (i : Fin 5) : ℕ :=
  if i.val=0 then 3 else if i.val=1 then 10 else if i.val=2 then 7 else
    if i.val=3 then 11 else 4

/-- Uniform label count for the actual core's direct sum. No fixed
finite width extrapolation is used: one adjacent pair suffices at
every width and height, and the same counts give all radial labels. -/
theorem eleven_core_literal_subdivision {B H : ℕ}
    (hL : 3*B≤H) (hU : H≤4*B) :
    ∃ (t : Fin 4) (x y : ℕ),
      B=x*ECoreWidth t.castSucc+y*ECoreWidth t.succ ∧
      H=x*ECoreHeight t.castSucc+y*ECoreHeight t.succ ∧
      8*B-H=x*(8*ECoreWidth t.castSucc-ECoreHeight t.castSucc)+
        y*(8*ECoreWidth t.succ-ECoreHeight t.succ) := by
  by_cases h1 : 3*H≤10*B
  · refine ⟨0,10*B-3*H,H-3*B,?_⟩
    change B=(10*B-3*H)*1+(H-3*B)*3 ∧
      H=(10*B-3*H)*3+(H-3*B)*10 ∧
      8*B-H=(10*B-3*H)*5+(H-3*B)*14
    omega
  by_cases h2 : 2*H≤7*B
  · refine ⟨1,7*B-2*H,3*H-10*B,?_⟩
    change B=(7*B-2*H)*3+(3*H-10*B)*2 ∧
      H=(7*B-2*H)*10+(3*H-10*B)*7 ∧
      8*B-H=(7*B-2*H)*14+(3*H-10*B)*9
    omega
  by_cases h3 : 3*H≤11*B
  · refine ⟨2,11*B-3*H,2*H-7*B,?_⟩
    change B=(11*B-3*H)*2+(2*H-7*B)*3 ∧
      H=(11*B-3*H)*7+(2*H-7*B)*11 ∧
      8*B-H=(11*B-3*H)*9+(2*H-7*B)*13
    omega
  · refine ⟨3,4*B-H,3*H-11*B,?_⟩
    change B=(4*B-H)*3+(3*H-11*B)*1 ∧
      H=(4*B-H)*11+(3*H-11*B)*4 ∧
      8*B-H=(4*B-H)*13+(3*H-11*B)*4
    omega

#print axioms eleven_core_literal_subdivision
end RectangularH3.ElevenCore
