import SingleLiftG59
import BudgetG59
namespace RectangularH3.G59
open scoped Nat

theorem hard_critical_gates {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b<c) (hc : c+2<a+b)
    (he : b+c=2*(2*expected a b c/a)+(a-1)) :
    let k := 2*expected a b c/a
    let ell := a-(2*expected a b c)%a
    4≤k ∧ k+1≤b ∧ b≤2*k ∧ 1≤ell ∧ 2*ell≤a ∧
      2*expected a b c = a*k+(a-ell) := by
  dsimp only
  let r := expected a b c
  let k := 2*r/a
  let h := (2*r)%a
  let ell := a-h
  change b+c=2*k+(a-1) at he
  change 4≤k ∧ k+1≤b ∧ b≤2*k ∧ 1≤ell ∧ 2*ell≤a ∧ 2*r=a*k+(a-ell)
  have hk : 4≤k := by
    by_contra! hh
    have hA : a=4 := by omega
    have hB : b=4 := by omega
    have hC : c=5 := by omega
    subst a b c
    have hr : expected 4 4 5 = 8 := by decide
    simp [k,r,hr] at hh
  have hmod : h<a := Nat.mod_lt _ (by omega)
  have hdiv : h+a*k=2*r := Nat.mod_add_div _ _
  have hf := floor_critical ha hab hbc.le hc
  change a*(b+c-a+2) < 4*r at hf
  have hB : b+c-a+2=2*k+1 := by omega
  rw [hB,show a*(2*k+1)=2*(a*k)+a by ring] at hf
  dsimp [ell]
  omega

theorem hard_critical_single_tick {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b<c) (hc : c+2<a+b)
    (he : b+c=2*(2*expected a b c/a)+(a-1))
    (hone : a-(2*expected a b c)%a=1)
    (hcore : SpanAt a b c) :
    GridSpan a (b+2) (c+2) (expected a b c+a) := by
  obtain ⟨hk,hk',hk'',_,_,hR⟩ := hard_critical_gates ha hab hbc hc he
  rw [hone] at hR
  exact hard_width_single_grid ha (by omega) hR hbc.le hk' hk'' he hcore

#print axioms hard_critical_gates
#print axioms hard_critical_single_tick
end RectangularH3.G59
