import JumpKernel
import Square61

/-! Relate the binary jump to the literal generators of all 61 remaining
formats. The fallback outside the range makes the rewrite unconditional. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open LiteralParameterGlue HeadCoreFiniteKernel Square61
set_option maxHeartbeats 4500000
set_option maxRecDepth 13500

def lookup (seed i:ℕ) : ℕ :=
  if i+1<2^20 then Jump.fast seed i else draw seed i

theorem draw_lookup : draw = lookup := by
  funext seed i
  unfold lookup
  split
  · exact Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) seed i (by assumption)
  · rfl

def used (f:Format) :=
  max (f.q*f.a) (2*f.k*f.h + f.n*f.a*(f.a+2*(f.h+2)))

theorem bound61 : ∀ i:Fin 61,used (spec i) < 2^20 := by decide +kernel

theorem exact_draw (i:Fin 61) (seed j:ℕ) (hj:j<used (spec i)) :
    draw seed j=Jump.fast seed j :=
  Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) seed j
    (Nat.lt_of_le_of_lt hj (bound61 i))

#print axioms draw_lookup
#print axioms bound61
#print axioms exact_draw
end ResearchVerification.Friedland.SquareH2.PivotWitness
