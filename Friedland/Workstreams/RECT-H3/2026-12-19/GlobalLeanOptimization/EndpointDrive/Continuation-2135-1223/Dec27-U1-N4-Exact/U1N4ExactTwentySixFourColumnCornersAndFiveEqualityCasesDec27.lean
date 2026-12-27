import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107.YearEnd
abbrev N4ResidualFiveActualPairsDec27 (k n : Nat) : Prop :=
 (k = 41 ∧ n = 54) ∨ (k = 63 ∧ n = 83) ∨ (k = 82 ∧ n = 108) ∨
 (k = 85 ∧ n = 112) ∨ (k = 101 ∧ n = 133)
abbrev N4CornerPairDec27 (k n v l : Nat) : Prop :=
 (v+3 ≤ k) ∧ l*k ≤ v*n ∧ v*n < (l+1)*k ∧
   (l+4)*k ≤ (v+3)*n ∧ (v+3)*n < (l+5)*k
/-- The actual original support prefixes are selected using inequalities, so
this classification is valid regardless of the decomposition n=k*m+p. -/
theorem n4_exact_integer_alternative_for_nested_four_column_prefixes_dec27
 {k n : Nat} (kpos : 0 < k) (nle : n ≤ 133) (paid : 133*k ≤ 101*n)
 (density : 93*n ≤ 123*k) :
 (N4CornerPairDec27 k n 19 25 ∧ ¬N4ResidualFiveActualPairsDec27 k n) ∨
 (N4ResidualFiveActualPairsDec27 k n ∧ N4CornerPairDec27 k n 16 21) := by
 let d := 4*k - 3*n
 have dd : 3*n+d=4*k := by dsimp[d];omega
 have de : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
 by_cases hi : 22*d ≤ k
 · left; constructor
   · unfold N4CornerPairDec27; omega
   · unfold N4ResidualFiveActualPairsDec27; omega
 · right
   have res : N4ResidualFiveActualPairsDec27 k n := by
     unfold N4ResidualFiveActualPairsDec27
     rcases de with h|h|h|h|h <;> omega
   refine ⟨res,?_⟩
   rcases res with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
/-- The four-owner relation costs 15 in addition to the individual-owner
charges.  Neither generic position nor full=123 is assumed. -/
theorem n4_four_owner_bill_excludes_the_true_nineteen_row_prefix_dec27
 {F S C : Nat} (base : 25*93 ≤ S) (extra : 25*F ≤ S+25*30)
 (common : 15 ≤ C) : ¬ S + C ≤ 19*F := by omega
theorem n4_four_owner_invoice_is_rigid_at_the_true_sixteen_row_prefix_dec27
 {F S C : Nat} (base : 21*93 ≤ S) (extra : 21*F ≤ S+21*30)
 (common : 15 ≤ C) (capped : S+C ≤ 16*F) :
 F=123 ∧ S=1953 ∧ C=15 ∧ S+C=16*F := by omega
#print axioms n4_exact_integer_alternative_for_nested_four_column_prefixes_dec27
#print axioms n4_four_owner_bill_excludes_the_true_nineteen_row_prefix_dec27
#print axioms n4_four_owner_invoice_is_rigid_at_the_true_sixteen_row_prefix_dec27
end RectangularH3.Backwards107.YearEnd
