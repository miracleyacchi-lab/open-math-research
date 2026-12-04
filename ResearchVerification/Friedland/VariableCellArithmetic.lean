import Mathlib

namespace ResearchVerification.Friedland.VariableCellArithmetic

/-- Unclipped local dimension budget for a variable-width cell. -/
theorem width_cell_budget (a h w c d : ℤ) :
    h*w*c - h*(h+w+c-2) - h*(a-h) - w*h*(d-1) =
      h*((w-1)*c-a-w*d+2) := by
  ring

/-- Budget identity explaining the two-row pre-column normal count. -/
theorem two_row_budget (w c s u v : ℤ) :
    2*w*c-s*(w+c)-2*u-w*v =
      s*(c-(s+v))+(w-s)*(2*c-(s+v))-2*u := by
  ring

/-- A perfect total budget forces zero aggregate slack in the row blocks. -/
theorem perfect_row_budget (a b c r h s : ℤ)
    (hp : r*(a+b+c-2)=a*b*c) :
    a*(h*b*c-h*r-s*(b+c-2)) = (h*r-a*s)*(b+c-2) := by
  calc
    a*(h*b*c-h*r-s*(b+c-2)) =
        h*(a*b*c-r*a)-a*s*(b+c-2) := by ring
    _ = (h*r-a*s)*(b+c-2) := by rw [← hp]; ring

/-- Perfect-budget odd local point count family. -/
theorem odd_count_family (p : ℤ) :
    let a := 4*p+14
    let b := p*(p+4)
    let c := (p+2)^2
    let s := p*(p+2)
    let r := (2*p+7)*s
    r*(a+b+c-2)=a*b*c ∧ 2*r=a*s := by
  dsimp
  constructor <;> ring

/-- Arithmetic behind the unbounded block-size obstruction. -/
theorem unbounded_block_denominators (d : ℤ) :
    let q := d^2-1
    let a := q*(3*d-2)
    let b := 2*d
    let c := a+4*d-2
    let r := a*d+q
    r*(a+b+c-2)=a*b*c ∧
    r*(3*d-2)=a*(d*(3*d-2)+1) ∧
    d*r=c*(d^2-1) := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

/-- Perfect budget with equal column widths. -/
theorem equal_width_family (w d c : ℤ) :
    let b := w*d
    let a := (w-1)*c-b+2
    let r := a*d
    r*(a+b+c-2)=a*b*c := by
  dsimp
  ring

#print axioms width_cell_budget
#print axioms two_row_budget
#print axioms perfect_row_budget
#print axioms odd_count_family
#print axioms unbounded_block_denominators
#print axioms equal_width_family

end ResearchVerification.Friedland.VariableCellArithmetic
