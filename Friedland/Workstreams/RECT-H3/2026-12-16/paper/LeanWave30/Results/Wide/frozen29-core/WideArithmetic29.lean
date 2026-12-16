import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Scalar gates for the rational-density block construction. -/
namespace RectangularH3.Wide29
variable {a b c w t v q p D y n s : ℕ}

theorem coin (ht : 0<t) (hn : t*(t-1) ≤ n) :
    ∃ i j, n=t*i+(t+1)*j := by
  have h := Nat.mod_add_div n t
  have hd : t-1 ≤ n/t := (Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])
  have hr : n%t ≤ n/t := by have := Nat.mod_lt n ht; omega
  refine ⟨n/t-n%t,n%t,?_⟩
  rw [Nat.add_mul, Nat.one_mul,← Nat.add_assoc,← Nat.mul_add, Nat.sub_add_cancel hr,Nat.add_comm]
  exact h.symm

theorem same_residue (hw : w≤c) (he : w%q=c%q) : ∃ k, c=w+q*k := by
  obtain rfl|hq : q=0 ∨ 0<q := by omega
  · simp only [Nat.mod_zero] at he
    exact ⟨0,by omega⟩
  refine ⟨c/q-w/q,?_⟩
  have hq' := Nat.div_le_div_right (c:=q) hw
  have ho := Nat.mod_add_div w q
  have hc := Nat.mod_add_div c q
  rw [Nat.mul_sub]
  omega

/-- The base seed is allowed a loss of q-1 in the scaled budget.
Divisibility by q on the required side absorbs precisely this loss. -/
theorem seed_budget (ha : 2≤a)
    (hw : p*(a+q*t-2)+q*y < D*w+q)
    (h : D*(w+q*s) ≤ p*(a+q*n-2)) :
    p*t + (y+D*s) ≤ p*n := by
  have ee (j : ℕ) : p*(a+q*j-2)=p*(a-2)+q*(p*j) := by
    rw [show a+q*j-2=a-2+q*j by omega]
    ring
  rw [ee] at hw h
  have e₁ : D*(w+q*s)=D*w+q*(D*s) := by ring
  rw [e₁] at h
  by_contra! hn
  have hq₁ := Nat.mul_le_mul_left q (show p*n+1 ≤ p*t+(y+D*s) by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add] at hq₁
  omega

theorem upper_ratio (hn : 0<n) (hD : D+p=q*a)
    (h : a*(q*n)*c ≤ (a+q*n-2+c)*(p*n)) : D*c ≤ p*(a+q*n-2) := by
  let L := a+q*n-2
  have hl : a*(q*n)*c = n*(D*c)+n*(p*c) := by
    calc
      _ = n*((q*a)*c) := by ring
      _ = _ := by rw [←hD]; ring
  have hu : (L+c)*(p*n) = n*(p*L)+n*(p*c) := by ring
  change _ ≤ (L+c)*(p*n) at h
  rw [hl,hu] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h) hn

#print axioms coin
#print axioms same_residue
#print axioms seed_budget
#print axioms upper_ratio
end RectangularH3.Wide29
