import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.MatchingCaseThree

/-- Exact fill in independent sectors: input is the rank capacity,
not an inferred rank theorem about the original tangent sum. -/
theorem perfect_group_counts {I : Type*} [Fintype I] {R L E c : ℕ}
    (hL : 0<L) (hR : R*L=E*c)
    (N d : I→ℕ) (hN : ∑ i,N i=R) (hd : ∑ i,d i=c)
    (hcap : ∀ i, (c-d i)*E≤(R-N i)*L) :
    ∀ i, c*N i=R*d i := by
  classical
  have hle (i : I) : c*N i≤R*d i := by
    have hNi : N i≤R := by
      rw [← hN]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hdi : d i≤c := by
      rw [← hd]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have A : (R-N i)*L+N i*L=R*L := by rw [← Nat.add_mul,Nat.sub_add_cancel hNi]
    have B : (c-d i)*E+d i*E=E*c := by
      rw [← Nat.add_mul,Nat.sub_add_cancel hdi,Nat.mul_comm]
    have hNE : N i*L≤d i*E := by have C := hcap i; omega
    have hProd := Nat.mul_le_mul_right c hNE
    have hLHS : N i*L*c=(c*N i)*L := by ring
    have hRHS : d i*E*c=(R*d i)*L := by
      calc
        _ = d i*(E*c) := by ring
        _ = d i*(R*L) := by rw [hR]
        _ = _ := by ring
    rw [hLHS,hRHS] at hProd
    exact Nat.le_of_mul_le_mul_right hProd hL
  intro i
  by_contra! hin
  have hlt : c*N i<R*d i := lt_of_le_of_ne (hle i) hin
  have H := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => hle j) ⟨i,Finset.mem_univ i,hlt⟩
  rw [← Finset.mul_sum,← Finset.mul_sum,hN,hd,Nat.mul_comm c R] at H
  exact (Nat.lt_irrefl _ H)

theorem seven39_group_multiple {N d : ℕ} (h : 40*N=130*d) : 4∣d := by omega

theorem seven70_group_multiple {N d : ℕ} (h : 72*N=240*d) : 3∣d := by omega

#print axioms perfect_group_counts
#print axioms seven39_group_multiple
#print axioms seven70_group_multiple
end RectangularH3.MatchingCaseThree
