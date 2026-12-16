import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.RCases

namespace RectangularH3.Four.PairedArithmetic

/-- Recenter the paired equation without natural-number truncation. -/
theorem shifted_gap35 {k l D δ : Nat}
    (hg : k*l=(k+2*D+1)*(D+2)+δ) :
    k*(l-(D+2))=(2*D+1)*(D+2)+δ := by
  rw [Nat.mul_sub,hg,show k+2*D+1=k+(2*D+1) by omega,Nat.add_mul]
  omega

/-- A fixed D leaves a finite list of paired b, with no assumption on c. -/
theorem b_bound35 {b k l D δ : Nat}
    (hb : b=k+D+1) (hl : D+3≤l) (hδ : δ≤D)
    (hg : k*l=(b+D)*(D+2)+δ) :
    b≤(2*D+1)*(D+2)+2*D+1 := by
  rw [show b+D=k+2*D+1 by omega] at hg
  have h := shifted_gap35 hg
  have hk := Nat.mul_le_mul_left k (show 1≤l-(D+2) by omega)
  rw [Nat.mul_one,h] at hk
  omega

/-- Exact candidates in the first two D layers, without a bound on b. -/
theorem small_D35 {b c k l D δ : Nat}
    (hb : b=k+D+1) (hc : c=b+D+1+l)
    (hd : 0<δ) (hδ : δ≤D) (hl : D+3≤l)
    (hg : k*l=(b+D)*(D+2)+δ) (hx : 2*δ+l≤3*D+3)
    (hD : D≤2) :
    (D=1 ∧ b=12 ∧ c=18) ∨
    (D=2 ∧ ((b=10 ∧ c=20) ∨ (b=24 ∧ c=32) ∨ (b=25 ∧ c=33))) := by
  rw [show b+D=k+2*D+1 by omega] at hg
  have h := shifted_gap35 hg
  rcases (show D=1 ∨ D=2 by omega) with e|e
  · subst D
    have eδ : δ=1 := by omega
    have el : l=4 := by omega
    subst δ
    subst l
    exact .inl ⟨rfl,by omega,by omega⟩
  · subst D
    apply Or.inr
    refine ⟨rfl,?_⟩
    rcases (show δ=1 ∨ δ=2 by omega) with e|e
    · subst δ
      rcases (show l=5 ∨ l=6 ∨ l=7 by omega) with e|e|e
      · subst l
        exact .inr (.inl ⟨by omega,by omega⟩)
      · subst l
        omega
      · subst l
        exact .inl ⟨by omega,by omega⟩
    · subst δ
      have el : l=5 := by omega
      subst l
      exact .inr (.inr ⟨by omega,by omega⟩)

#print axioms shifted_gap35
#print axioms b_bound35
#print axioms small_D35
end RectangularH3.Four.PairedArithmetic
