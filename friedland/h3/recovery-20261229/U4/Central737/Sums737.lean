import V24Degree
namespace RectangularH3
open Finset
set_option Elab.async false
set_option maxHeartbeats 3000000
theorem subsum737 (n z : ℕ) (h : 2*z≤n*(n-1)) :
    ∃ A:Finset ℕ, A⊆range n ∧ ∑ i∈A,i=z := by
  induction n generalizing z with
  | zero =>
    refine ⟨∅, empty_subset _, by rw [sum_empty];simp at h;omega⟩
  | succ n ih =>
    rw [Nat.add_sub_cancel] at h
    by_cases q:n≤z
    · have cap:2*(z-n)≤n*(n-1):=by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
        rw [Nat.add_mul,Nat.one_mul] at h
        omega
      obtain ⟨A,r,e⟩:=ih (z-n) cap
      have t:n∉A:=fun m=>Nat.lt_irrefl n (mem_range.mp (r m))
      refine ⟨insert n A,?_,by rw [sum_insert t,e];omega⟩
      rw [range_add_one]
      exact insert_subset_insert _ r
    · have cap:2*z≤n*(n-1):=by
        by_cases k:n=1
        · subst n;omega
        have w:=Nat.mul_le_mul_right (n-1) (show 2≤n by omega)
        omega
      obtain ⟨A,r,e⟩:=ih z cap
      exact ⟨A,r.trans (range_mono (Nat.le_succ _)),e⟩
#print axioms subsum737
end RectangularH3
