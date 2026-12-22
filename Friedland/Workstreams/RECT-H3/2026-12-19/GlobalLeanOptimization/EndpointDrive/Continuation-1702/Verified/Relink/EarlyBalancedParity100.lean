import EarlyBalancedOwners100

/-! Exact even/odd high-count bounds for the actual balanced owner word. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem third_even_owner100 {a m R : Nat} (ha : 0 < a)
    (lo : a*(7*(2*m)+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*(2*m)+3)) :
    let h := R-a*m
    a*m+h=R ∧ 9*a ≤ 14*h ∧ 4*h<3*a ∧
      (∀ i, balancedOwner100 a R i = m ∨ balancedOwner100 a R i = m+1) := by
  have hq := (third_owner_divisor_parity100 ha lo hi m).1 rfl
  have hl : a*m ≤ R := by
    have hh := (Nat.le_div_iff_mul_le ha).mp (le_of_eq hq.symm)
    rwa [Nat.mul_comm] at hh
  dsimp
  have lo' : 14*(a*m)+9*a ≤ 14*R := by
    calc
      _ = a*(7*(2*m)+9) := by ring
      _ ≤ 14*R := by simpa only [← Nat.mul_assoc,Nat.reduceMul] using lo
  have hi' : 4*R < 4*(a*m)+3*a := by
    calc
      _ < a*(2*(2*m)+3) := by simpa only [← Nat.mul_assoc,Nat.reduceMul] using hi
      _ = _ := by ring
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i
  have hh := balanced_owner_bounds100 ha (R:=R) i
  rw [hq] at hh
  omega

theorem third_odd_owner100 {a m R : Nat} (ha : 0 < a)
    (lo : a*(7*(2*m+1)+9) ≤ 7*(2*R)) (hi : 2*(2*R) < a*(2*(2*m+1)+3)) :
    let h := R-a*(m+1)
    a*(m+1)+h=R ∧ a ≤ 7*h ∧ 4*h<a ∧
      (∀ i, balancedOwner100 a R i = m+1 ∨ balancedOwner100 a R i = m+2) := by
  have hq := (third_owner_divisor_parity100 ha lo hi m).2 rfl
  have hl : a*(m+1) ≤ R := by
    have hh := (Nat.le_div_iff_mul_le ha).mp (le_of_eq hq.symm)
    rwa [Nat.mul_comm] at hh
  dsimp
  have lo' : 14*(a*(m+1))+2*a ≤ 14*R := by
    calc
      _ = a*(7*(2*m+1)+9) := by ring
      _ ≤ 14*R := by simpa only [← Nat.mul_assoc,Nat.reduceMul] using lo
  have hi' : 4*R < 4*(a*(m+1))+a := by
    calc
      _ < a*(2*(2*m+1)+3) := by simpa only [← Nat.mul_assoc,Nat.reduceMul] using hi
      _ = _ := by ring
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i
  have hh := balanced_owner_bounds100 ha (R:=R) i
  rw [hq] at hh
  omega

#print axioms third_even_owner100
#print axioms third_odd_owner100
end RectangularH3.EarlyTransport46
