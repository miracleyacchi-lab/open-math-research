import Lean.Elab.Tactic.Omega

/-! Exact finite arithmetic partition for the first positive four-row
remainders.  No rank conclusion is drawn by the integer part alone. -/
namespace RectangularH3.Four.PairedArithmetic

theorem first_deficits {b c k l m D δ : Nat}
    (hb : b=k+D+1) (hm : m=b+D) (hc : c=m+1+l)
    (hk : D+3≤k) (hd : 0<δ) (hd' : δ≤D)
    (hgap : k*l=m*(D+2)+δ) (hs : 2*δ+l≤3*D+3) (small : b≤15) :
    (b=10 ∧ c=20) ∨ (b=12 ∧ c=18) ∨ (b=13 ∧ c=26) := by
  have hg : D=1 ∨ D=2 ∨ D=3 ∨ D=4 ∨ D=5 := by omega
  have hh : k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 :=
    by omega
  rcases hg with rfl|rfl|rfl|rfl|rfl <;>
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms first_deficits
end RectangularH3.Four.PairedArithmetic
