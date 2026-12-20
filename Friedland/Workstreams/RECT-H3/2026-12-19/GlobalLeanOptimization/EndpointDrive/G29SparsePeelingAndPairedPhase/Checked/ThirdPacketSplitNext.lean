import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.EarlyTransport46

def splitThirdPacketNext (P n : ℕ) : List ℕ :=
  if n=0 then [] else (P+n%P)::List.replicate (n/P-1) P

theorem splitThirdPacketNext_sum (P n : ℕ) (hP : 0<P) (hn : n=0 ∨ P≤n) :
    (splitThirdPacketNext P n).sum=n := by
  by_cases hz : n=0
  · simp [splitThirdPacketNext,hz]
  · have hq : 1≤n/P := (Nat.le_div_iff_mul_le hP).mpr (by simpa only [one_mul] using (hn.resolve_left hz))
    simp only [splitThirdPacketNext,if_neg hz,List.sum_cons,List.sum_replicate_nat]
    have hh : n/P-1+1=n/P := by omega
    have hv := congrArg (fun i => i*P) hh
    rw [Nat.add_mul,one_mul] at hv
    have he := Nat.mod_add_div n P
    rw [Nat.mul_comm P (n/P)] at he
    omega

theorem splitThirdPacketNext_mem (P n m : ℕ) (hP : 0<P)
    (hm : m∈splitThirdPacketNext P n) : P≤m ∧ m≤2*P-1 := by
  by_cases hz : n=0
  · simp [splitThirdPacketNext,hz] at hm
  · simp only [splitThirdPacketNext,if_neg hz,List.mem_cons] at hm
    rcases hm with rfl | hm
    · have hh := Nat.mod_lt n hP
      omega
    · have hh : m=P := List.eq_of_mem_replicate hm
      omega

#print axioms splitThirdPacketNext_sum
#print axioms splitThirdPacketNext_mem
end RectangularH3.EarlyTransport46
