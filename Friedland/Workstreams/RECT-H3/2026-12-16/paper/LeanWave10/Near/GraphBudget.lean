import FourOwnerCounts

namespace RectangularH3.FourOwner
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The graph-independent global slack, for any number of full receivers
per donor. A weight may be the indicator of a genuine full edge; no graph
hypotheses are needed for the cancellation identity itself. -/
theorem weighted_graph_budget (W : ι → ι → ℤ) (M : ι → ℤ) (b c : ℤ) :
    let a : ℤ := Fintype.card ι
    let r := ∑ i, M i
    let K := fun i => b-M i
    let d := fun i => M i-1-∑ j, W i j*(K j-1)
    let incoming := fun j => ∑ i, W i j*M i
    let e := fun j => c-M j-incoming j
    let X := fun j => K j*e j-r+M j+incoming j
    (∑ i, M i*d i) - (∑ j, X j) = r*(a+b-2)-c*(a*b-r) := by
  dsimp only
  let a : ℤ := Fintype.card ι
  let r := ∑ i, M i
  let F (i j : ι) : ℤ := M i*(W i j*(b-M j-1))
  let V (j : ι) : ℤ := ∑ i, W i j*M i
  have hdonor (i : ι) :
      M i*(M i-1-∑ j, W i j*(b-M j-1)) = M i*(M i-1) - ∑ j, F i j := by
    rw [mul_sub,Finset.mul_sum]
  have hrecv (j : ι) :
      (b-M j)*(c-M j-V j)-r+M j+V j =
          ((b-M j)*(c-M j)-r+M j) - ∑ i, F i j := by
    have hV : (b-M j-1)*V j=∑ i, F i j := by
      unfold V F
      rw [Finset.mul_sum]
      congr 1
      funext i
      ring
    rw [← hV]
    ring
  change (∑ i, M i*(M i-1-∑ j, W i j*(b-M j-1))) -
    (∑ j, ((b-M j)*(c-M j-V j)-r+M j+V j)) = _
  simp_rw [hdonor,hrecv,Finset.sum_sub_distrib]
  have hcross : (∑ i, ∑ j, F i j) = ∑ j, ∑ i, F i j := Finset.sum_comm
  rw [hcross]
  have hbase :
      (∑ i, M i*(M i-1)) - ∑ j, ((b-M j)*(c-M j)-r+M j)
        = r*(a+b-2)-c*(a*b-r) := by
    rw [← Finset.sum_sub_distrib]
    have hh (i : ι) :
        M i*(M i-1)-((b-M i)*(c-M i)-r+M i) =
          ((b+c-2)*M i+(r-b*c)) := by ring
    simp_rw [hh,Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (b+c-2)*r+a*(r-b*c) = _
    ring
  rw [← hbase]
  abel

#print axioms weighted_graph_budget
end RectangularH3.FourOwner
