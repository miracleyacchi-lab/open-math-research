import OddFamilyArith21
import OddTailGate21

namespace RectangularH3.ShortPencil.Wide

/-- An unbounded strict family reached by a three-owner two-slice
allocation and three owners on the odd terminal slice. -/
theorem odd_family_grid {m : ℕ} (hm : 1≤m) :
    let a := oddFamilyA m
    let c := 2*oddFamilyN m+1
    Strict a a c ∧ GridSpan a a c (expected a a c) := by
  intro a c
  have hc : c=2*oddFamilyN m+1 := rfl
  have hn : c/2=oddFamilyN m := by omega
  have hp := odd_family_budget hm
  refine ⟨hp.1,odd_gate_grid ?_⟩
  exact ⟨by omega, by rw [hn];exact hp.2⟩

theorem all_odd_family_grid {k : ℕ} (hk : 1≤k) :
    let a := oddFamilyA (2*k)
    let c := 2*oddFamilyN (2*k)+1
    a%2=1 ∧ c%2=1 ∧ Strict a a c ∧ GridSpan a a c (expected a a c) := by
  intro a c
  have ha : a=3*(2*k)+3 := rfl
  have hc : c=2*oddFamilyN (2*k)+1 := rfl
  have h := odd_family_grid (m:=2*k) (by omega)
  exact ⟨by omega,by omega,h.1,h.2⟩

#print axioms odd_family_grid
#print axioms all_odd_family_grid
end RectangularH3.ShortPencil.Wide
