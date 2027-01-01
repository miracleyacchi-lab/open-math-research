import U2Stage45
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable {a b c r d e l m j w p t : ℕ}

theorem capacities49 (ha : 4*j+1 ≤ a) (jb : 6*j+1 ≤ b) (hj : 3 ≤ j)
    (hlo : b ≤ e) (hi : e+j < 3*b) (j2 : j*j+2 ≤ e+j) :
    let D := (e+j)/b+1
    let x := (e+j)%b
    let y := b-(x+1)
    2 ≤ D ∧ D ≤ 3 ∧ j*j ≤ x*D + y*(D-1) ∧
      j*j+j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1)) := by
  let D := (e+j)/b+1
  let x := (e+j)%b
  let y := b-(x+1)
  have bp : 0 < b := by omega
  have bot : 2 ≤ D := Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr (by omega))
  have top : D ≤ 3 := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul bp).mpr (by omega))
  have xy : x+y+1 = b := by have hx : x<b := Nat.mod_lt _ bp; unfold y; omega
  have total : x+(D-1)*b = e+j := by
    dsimp only [D,x]
    rw [Nat.add_sub_cancel,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have p : x*D+y*(D-1)+D = e+j+1 := by
    have dx := Nat.sub_add_cancel (show 1 ≤ D by omega)
    have slide := congrArg (fun z => (D-1)*z) xy
    have rise := congrArg (fun z => x*z) dx
    grind
  refine ⟨bot,top,?_,?_⟩
  · change j*j ≤ x*D+y*(D-1)
    omega
  · change j*j+j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1))
    have n := Nat.mul_le_mul_right (a-(j+1)) (Nat.mul_le_mul_left j top)
    have k := Nat.mul_le_mul_left j (show j+3*(a-(j+1)) ≤ 6*(a-(2*j+1)) by omega)
    have w := Nat.mul_le_mul_right (a-(2*j+1)) (show 6*j ≤ b-1 by omega)
    have v1 : j*(j+3*(a-(j+1))) = j*j+j*3*(a-(j+1)) := by grind
    have v2 : j*(6*(a-(2*j+1))) = 6*j*(a-(2*j+1)) := by grind
    omega

/-- Preserve the exact x and y in the first of the three Hall inequalities. -/
theorem feasible49 (ha : 4*j+1 ≤ a) (jb : 6*j+1 ≤ b) (hj : 3 ≤ j)
    (hlo : b ≤ e) (hi : e+j < 3*b) (j2 : j*j+2 ≤ e+j) :
    Hall19.Feasible a b e j := by
  let D := (e+j)/b+1
  let x := (e+j)%b
  let y := b-(x+1)
  obtain ⟨bot,top,first,last⟩ := capacities49 ha jb hj hlo hi j2
  change 2 ≤ D at bot
  change D ≤ 3 at top
  change j*j ≤ x*D+y*(D-1) at first
  change j*j + j*D*(a-(j+1)) ≤ (b-1)*(a-(2*j+1)) at last
  have xy : x+y+1=b := by have hx : x<b := Nat.mod_lt _ (by omega); unfold y; omega
  have localBound (z : Nat) (low : D-1 ≤ z) (high : z ≤ D) :
      1+(j+1-z)*(D-1) ≤ a ∧ z ≤ Hall19.P a j D z ∧
      a-(2*j+1) ≤ Hall19.U a j D z ∧ a-(2*j+1) ≤ Hall19.H a j D z := by
    have cap := Nat.mul_le_mul (show j+1-z ≤ j by omega) (show D-1 ≤ 2 by omega)
    unfold Hall19.H Hall19.U Hall19.P Hall19.V
    omega
  obtain ⟨t₁,p₁,u₁,h₁⟩ := localBound D (by omega) (Nat.le_refl _)
  obtain ⟨t₂,p₂,u₂,h₂⟩ := localBound (D-1) (Nat.le_refl _) (by omega)
  have supply {f : Nat → Nat} (up : a-(2*j+1) ≤ f D) (dn : a-(2*j+1) ≤ f (D-1)) :
      (b-1)*(a-(2*j+1)) ≤ Hall19.after D x y f := by
    rw [show b-1 = x+y by omega, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ up) (Nat.mul_le_mul_left _ dn)
  exact ⟨bot,show D ≤ a by omega,t₁,fun _ => t₂,
    Nat.le_trans first (Nat.add_le_add (Nat.mul_le_mul_left x p₁) (Nat.mul_le_mul_left y p₂)),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans last (supply u₁ u₂)),Nat.le_trans last (supply h₁ h₂)⟩



#print axioms feasible49
end RectangularH3.U2Jan
