import FourOwnerCounts

namespace RectangularH3.FourOwner
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A cyclic slot budget is exactly the critical-rank slack. This is true
without equal owner sizes and without assumptions on the signs of local
demands. It does not assert that a transport realizing that budget exists. -/
theorem signed_budget (S : Equiv.Perm ι) (M : ι → ℤ) (b c : ℤ) :
    let a : ℤ := Fintype.card ι
    let r := ∑ i, M i
    let K := fun i => b-M i
    let d := fun i => M i + M (S i) - b
    let e := fun i => c-M i-M (S.symm i)
    let X := fun i => K i * e i - r + M i + M (S.symm i)
    (∑ i, M i * d i) - (∑ i, X i) = r*(a+b-2) - c*(a*b-r) := by
  dsimp only
  let r := ∑ i, M i
  let a : ℤ := Fintype.card ι
  have C : (∑ i, M i * M (S i)) = ∑ i, M i * M (S.symm i) := by
    have h := Equiv.sum_comp S (fun i => M i * M (S.symm i))
    simpa [mul_comm] using h
  have H : (∑ i, M (S.symm i)) = r := Equiv.sum_comp S.symm M
  have D : (∑ i, M i*(M i+M (S i)-b))
      = (∑ i, M i*M i) + (∑ i, M i*M (S i))-r*b := by
    simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [← Finset.sum_mul]
  have X : (∑ i : ι, ((b-M i)*(c-M i-M (S.symm i))-r+M i+M (S.symm i)))
      = a*(b*c-r)-(b+b+c-2)*r+(∑ i, M i*M i)+(∑ i, M i*M (S.symm i)) := by
    have local_sum (i : ι) :
        (b-M i)*(c-M i-M (S.symm i))-r+M i+M (S.symm i) =
          (b*c-r) - (b+c-1)*M i - (b-1)*M (S.symm i) +
            M i*M i + M i*M (S.symm i) := by ring
    simp_rw [local_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [show (∑ i : ι, (b+c-1)*M i)=(b+c-1)*r by rw [Finset.mul_sum]]
    rw [show (∑ i : ι, (b-1)*M (S.symm i))=(b-1)*r by exact (Equiv.sum_comp S.symm (fun i => (b-1)*M i)).trans (Finset.mul_sum Finset.univ M (b-1)).symm]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change a*(b*c)-a*r-(b+c-1)*r-(b-1)*r+_+_ = _
    ring
  change _ - (∑ i : ι, ((b-M i)*(c-M i-M (S.symm i))-r+M i+M (S.symm i)))
    = r*(a+b-2)-c*(a*b-r)
  rw [D,X,C]
  ring

#print axioms signed_budget
end RectangularH3.FourOwner
