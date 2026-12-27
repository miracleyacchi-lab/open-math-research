import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.PaperPencil

/-- Exact arithmetic interface of V24 §6.126 and §6.130 (19).
The two-dimensional coordinate owner count is the true free-cell
count; the dimension of external pairs is their true group bill.
This statement assumes the original rounding inequality and merely
converts it without any change of rank, deficit, or signs. -/
theorem v24_two_dimensional_true_owner_bill_le_the_original_external_group_bill_from_exact_rounding_dec27
  {B C k m n r E L out Sin Sout : ℕ}
  (b:m+k=B)(c:n+k=C)(volume:r+E=B*C)(len:L+2=B+C)(total:k+out=r)
  (pay:2*E+Sin≤k*L+Sout):
  2*m*n+k*n+m*k+Sin≤2*out+Sout := by
  have dimIdentity :
      (2*m*n+k*n+m*k+Sin)+k*(B+C)=2*B*C+Sin := by
    rw [←b,←c]
    ring
  have h1 : 2*B*C=2*r+2*E := by rw [←volume];ring
  have h2 : k*(B+C)=k*L+2*k := by rw [←len];ring
  rw [h1,h2] at dimIdentity
  omega

/-- The native outside group charge is the sum of EXACT group row
counts g*(2+g−1) = 2*g+g(g−1). No truncated integer capacity is
silently removed. -/
theorem v24_external_group_charge_equals_twice_all_outside_marks_plus_the_original_group_cost_dec27
    {g:ℕ}(sz:Fin g→ℕ)(pos:∀i,0<sz i):
    (∑ i,sz i*(2+sz i-1))=2*(∑i,sz i)+∑i,sz i*(sz i-1) := by
  classical
  have eq (i:Fin g):2+sz i-1=2+(sz i-1):=by have := pos i;omega
  simp_rw [eq,Nat.mul_add]
  rw [Finset.sum_add_distrib]
  have h : (∑i,sz i*2)=2*(∑i,sz i):=by simp [Nat.mul_comm 2,Finset.sum_mul]
  rw [h]

#print axioms v24_two_dimensional_true_owner_bill_le_the_original_external_group_bill_from_exact_rounding_dec27
#print axioms v24_external_group_charge_equals_twice_all_outside_marks_plus_the_original_group_cost_dec27
end RectangularH3.PaperPencil
