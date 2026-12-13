import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionHeadGap
import ResearchVerification.Friedland.SquareH2.OddCountSchedule
import ResearchVerification.Friedland.SquareH2.EvenFixedAllocation

/-! Exact adapter from the old Valid schedule to the new head gap.
The first import is staged from submission-kernel/HeadGap.lean.
This file is an uncompiled integration candidate. -/
namespace ResearchVerification.Friedland.SquareH2.ValidHeadGap

open SquareWidthAnchors EvenCountSchedule OddCountSchedule
open scoped BigOperators

theorem nextCarry_succ {n : ℕ} (C : Counts (n+1)) (i : Fin n) :
    nextCarry C i.castSucc=incoming C i.succ := by
  classical
  have hi : i.castSucc.val+1 < n+1 := by
    change i.val+1 < n+1
    have H := i.isLt
    omega
  unfold nextCarry
  rw [dif_pos hi]
  change (∑ j : Large,(j.val.val+1)*j.val.val*C i.succ j.val) =
    ∑ j : Fin 6,(j.val+1)*j.val*C i.succ j
  exact EvenFixedAllocation.sum_large (fun j : Fin 6 =>
    (j.val+1)*j.val*C i.succ j) (by
      change (0+1)*0*C i.succ 0=0
      simp)

theorem nextCarry_last {n : ℕ} (C : Counts (n+1)) :
    nextCarry C (Fin.last n)=0 := by
  simp [nextCarry]

theorem tail_sum {n : ℕ} (C : Counts (n+1)) :
    (∑ i : Fin n,nextCarry C i.succ)+nextCarry C 0 =
      ∑ i : Fin n,incoming C i.succ := by
  calc
    _ = ∑ i : Fin (n+1),nextCarry C i := by
      rw [Fin.sum_univ_succ]
      ac_rfl
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [nextCarry_last,add_zero,nextCarry_succ]

/-- Every valid schedule, irrespective of its encoded rows, avoids
the exceptional overmark boundary. -/
theorem valid_head_gap (s m : ℕ) (hs : 0 < s)
    (ha : 15 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : Valid s m hs rows) :
    2*s+1-5+2*marks (counts s rows) ⟨0,hs⟩ ≤ 3*m := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  let C := counts (n+1) rows
  let a := 2*(n+1)+1
  let r := expected a m
  let L := 2*m-2
  let v := m*m-r
  let k := marks C 0
  have htotal : k+(∑ i : Fin n,marks C i.succ)=r := by
    have H := h.1
    change (∑ i,marks C i)=r at H
    rw [Fin.sum_univ_succ] at H
    exact H
  have hp (i : Fin n) :
      2*v+incoming C i.succ ≤ marks C i.succ*L+nextCarry C i.succ := by
    have H := h.2.2 i.succ (by simp)
    exact H.2.2.2.2.2.1
  have hsum : (∑ i : Fin n, (2*v+incoming C i.succ)) ≤
      (∑ i : Fin n, (marks C i.succ*L+nextCarry C i.succ)) :=
    Finset.sum_le_sum (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul] at hsum
  have ht := tail_sum C
  have hprod := congrArg (fun x : ℕ => x*L) htotal
  rw [Nat.add_mul] at hprod
  obtain ⟨hr,hrlow,hrhigh⟩ := SquareGroupedArithmetic.rounding_bounds a m
    (by dsimp [a]; omega) hm
  change r ≤ m*m at hr
  change a*m*m ≤ (a+L)*r at hrlow
  change (a+L)*r < a*m*m+(a+L) at hrhigh
  have hb : k*L+2*n*v ≤ r*L := by
    nlinarith only [hsum,ht,hprod,Nat.zero_le (nextCarry C 0)]
  have hL : (L:ℤ)=2*(m:ℤ)-2 := by
    simp only [L,Nat.cast_sub (show 2  ≤  2*m by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hv : (v:ℤ)=(m:ℤ)^2-r := by
    simp only [v,Nat.cast_sub hr,Nat.cast_mul,pow_two]
  have hbc : (k:ℤ)*L+2*(n:ℤ)*v ≤ (r:ℤ)*L := by exact_mod_cast hb
  rw [hL,hv,pow_two] at hbc
  have hlo : (a:ℤ)*m*m ≤ ((a:ℤ)+L)*r := by exact_mod_cast hrlow
  have hhi : ((a:ℤ)+L)*r<(a:ℤ)*m*m+((a:ℤ)+L) := by exact_mod_cast hrhigh
  rw [hL, ← add_sub_assoc] at hlo hhi
  have haeq : (a:ℤ)-3=2*(n:ℤ) := by dsimp [a]; push_cast; ring
  have hbudget : (k:ℤ)*(2*m-2) ≤ (r:ℤ)*(2*m-2)-((a:ℤ)-3)*((m:ℤ)*m-r) := by
    rw [haeq]
    nlinarith only [hbc]
  have hg := HeadGap.head_gap (a:ℤ) (m:ℤ) (r:ℤ) (k:ℤ)
    (by dsimp [a]; push_cast; omega) (by exact_mod_cast hm)
    (by positivity) hlo hhi hbudget
  have hcast : ((a-5:ℕ):ℤ)=(a:ℤ)-5 := by
    rw [Nat.cast_sub (by dsimp [a]; omega),Nat.cast_ofNat]
  have hfinal : (((a-5:ℕ):ℤ))+2*(k:ℤ) ≤ 3*(m:ℤ) := by rw [hcast]; omega
  exact_mod_cast hfinal

#print axioms valid_head_gap
end ResearchVerification.Friedland.SquareH2.ValidHeadGap
