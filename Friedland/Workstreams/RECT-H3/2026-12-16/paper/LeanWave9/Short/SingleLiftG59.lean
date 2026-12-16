import SingleGraphG59
import HardFromGraphG59
namespace RectangularH3.G59
noncomputable section

/-- The entire one-low-row hard branch, including the literal residual
graph and true simultaneous eta lift. -/
theorem hard_width_single {a b c r k : ℕ} (ha : 4≤a) (h₁ : 1≤k)
    (hquota : 2*r=a*k+(a-1))
    (hb : b≤c) (hk : k+1≤b) (hk' : b≤2*k) (he : b+c=2*k+(a-1))
    (hcore : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  obtain ⟨e,R,high,h,hd,hm⟩ := ShortEdges.actual_single_graph ha h₁ hquota
  exact hard_width_from_graph e R h ha high k hd hb hk hk' he
    (fun l hl => Classical.choice (hm l hl)) hcore

theorem hard_width_single_grid {a b c r k : ℕ} (ha : 4≤a) (h₁ : 1≤k)
    (hquota : 2*r=a*k+(a-1))
    (hb : b≤c) (hk : k+1≤b) (hk' : b≤2*k) (he : b+c=2*k+(a-1))
    (hcore : ComplexSpan a b c r) :
    GridSpan a (b+2) (c+2) (r+a) :=
  grid_of_complex (hard_width_single ha h₁ hquota hb hk hk' he hcore)
#print axioms hard_width_single_grid
end
end RectangularH3.G59
