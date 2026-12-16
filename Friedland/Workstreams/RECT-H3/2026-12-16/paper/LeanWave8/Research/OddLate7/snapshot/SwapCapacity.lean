import FourCounts

/-! Route all checked slots while reserving two spare source coordinates
in the chosen exclusive color. This is a symbolic finite allocation. -/
namespace RectangularH3.Four

def sizesWithSpares (x y b : ℕ) (hx : 2 ≤ x) (hy₀ : 4 ≤ y)
    (hxy : x ≤ y) (hy : y ≤ x+1) (hlo : x+y+4 ≤ b) (hhi : b ≤ 2*(x+y)) :
    { D : GroupSizes x y b // 3 ≤ D.dim 1 } := by
  let d := b-(x+y+4)
  let u := min d (x-2)
  let v := min (d-u) (y-4)
  let w := min (d-u-v) (y+1-x)
  let z := d-u-v-w
  have hfits : z ≤ x+1-y := by
    dsimp only [z,w,v,u,d]
    omega
  let D (k : Fin 4) : ℕ := match k.val with
    | 0 => 1+u
    | 1 => 3+v
    | 2 => x+w
    | _ => y+z
  refine ⟨⟨D,?_,?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [D,marks]
    all_goals omega
  · intro i
    fin_cases i <;> simp [D,incoming,u,v,w] <;> omega
  · simp [D,Fin.sum_univ_succ]
    dsimp only [z,w,v,u,d]
    omega
  · simp [D]

end RectangularH3.Four
