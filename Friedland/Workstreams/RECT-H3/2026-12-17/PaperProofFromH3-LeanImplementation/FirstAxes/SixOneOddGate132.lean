import SixOneAllocation131

/-! Exact G52B gate for the Odd (A) recipient of SIX_ONE §2.
CUBEROOT refers to G52B for this branch: the cubic-root degeneration's
new regime ℓ < p' < 2ℓ never occurs in the actual odd receiver. -/
namespace RectangularH3.FirstAxes.SixOne

theorem six_odd_size_bounds {b : ℕ} (hb : 27 ≤ b) (g : Fin 6)
    (hg : g.val%2=1) :
    b/3 ≤ sixK b g ∧ sixK b g ≤ b/3+2 ∧
    2*(b/3)-2 ≤ recvPackets b g ∧ recvPackets b g ≤ 2*(b/3)+3 := by
  have hs : b%3<3 := Nat.mod_lt _ (by decide)
  fin_cases g <;> (try norm_num at hg)
  all_goals
    norm_num [recvPackets,evenPackets,sixM,sixK,Fin.val_add]
    (try split_ifs) <;> omega

/-- This is the full-evaluation case p=M of the original normalized test,
at local d=1. It neither imports nor assumes a general cubic-root rank. -/
theorem six_odd_G52B_gate {b U : ℕ} (hb : 27 ≤ b) (hU : U = 6 ∨ U = 7)
    {g : Fin 6} (hg : g.val%2=1) :
    let K := sixK b g
    let p := recvPackets b g
    let ell := U - sixD (g-2)
    2 < K ∧ 0 < ell ∧ K+3 ≤ p ∧
      2*p ≤ K*ell ∧ 2*ell ≤ p ∧ 2 ≤ p/ell := by
  dsimp only
  have he : sixD (g-2)=0 := by
    fin_cases g <;> (try norm_num at hg)
    all_goals decide
  rw [he, Nat.sub_zero]
  obtain ⟨hKlo,hKhi,hplo,hphi⟩ := six_odd_size_bounds hb g hg
  rcases hU with rfl|rfl <;> omega

#print axioms six_odd_size_bounds
#print axioms six_odd_G52B_gate
end RectangularH3.FirstAxes.SixOne
