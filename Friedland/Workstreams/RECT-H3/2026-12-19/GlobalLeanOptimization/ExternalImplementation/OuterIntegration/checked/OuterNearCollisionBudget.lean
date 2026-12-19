import Mathlib.Data.Nat.Basic

namespace RectangularH3.PaperOuter44.Receiver

/-- The near 5..8 one-donor argument uses only 24 residual third axes.
Each class has at most ceil(M/24) labels. The first bound pays the
distinct off-class slots and d anchors; the second pays the literal
independent middle factors in each third coordinate. -/
theorem near_collision_budget {M K d : ℕ}
    (hM : 5000≤M) (hK : M≤K+6) (hd : d≤6) :
    let s := (M+23)/24
    (d+1)*s+d≤M ∧ (d+1)*s≤K := by
  dsimp only
  let s := (M+23)/24
  change (d+1)*s+d≤M ∧ (d+1)*s≤K
  have hrs : s*24≤M+23 := Nat.div_mul_le_self _ _
  have hds : (d+1)*s≤7*s := Nat.mul_le_mul_right s (by omega)
  constructor <;> omega

#print axioms near_collision_budget
end RectangularH3.PaperOuter44.Receiver
