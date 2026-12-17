import FiveThirdPureBook105

namespace RectangularH3.FiveThird105
open scoped Nat

def expected105 (b : Nat) : Nat := (5*b*(b+6)) ⌈/⌉ (2*b+9)
def ownerSum105 (b : Nat) : Nat := ((List.range 5).map (owner b)).sum

def strictAndCritical105 (row : Row) : Bool :=
  decide (5 ≤ row.b ∧ row.b < row.b+6 ∧ row.b+6 < 4*(row.b-1) ∧
    expected105 row.b = ownerSum105 row.b ∧
    expected105 row.b ≠ (5*(2*row.b+3)) ⌈/⌉ 4 ∧
    ¬ 5 ∣ expected105 row.b ∧
    let L := row.b+3
    let E := 5*row.b-expected105 row.b
    2*L < E ∧ E < 3*(L-2))

theorem critical_book105 : book.all strictAndCritical105 = true := by decide +kernel

theorem exact_arithmetic_rows105 (b : Nat) (lo : 23 ≤ b) (hi : b ≤ 63) (odd : b%2=1) :
    ∃ row ∈ book, row.b = b ∧ goodRow row = true ∧ strictAndCritical105 row = true := by
  obtain ⟨row,hw,hb,hp⟩ := exact_rows105 b lo hi odd
  exact ⟨row,hw,hb,hp,List.all_eq_true.mp critical_book105 row hw⟩

#print axioms critical_book105
#print axioms exact_arithmetic_rows105
end RectangularH3.FiveThird105
