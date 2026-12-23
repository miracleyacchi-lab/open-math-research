import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace RectangularH3.AxisGraph
open scoped BigOperators

private theorem allocate_widths1550 {q : ℕ} (cap : Fin q→ℕ)
    {r : ℕ} (hr : r≤∑ i,cap i) :
    ∃ w : Fin q→ℕ,(∑ i,w i=r) ∧ ∀ i,w i≤cap i := by
  induction q generalizing r with
  | zero =>
    simp only [Fin.sum_univ_zero] at hr
    have h : r=0 := by omega
    exact ⟨0,by simp [h],fun i=>Fin.elim0 i⟩
  | succ q ih =>
    let first := min r (cap 0)
    have htail : r-first≤∑ i : Fin q,cap i.succ := by
      rw [Fin.sum_univ_succ] at hr
      dsimp [first]
      omega
    obtain ⟨tail,ht,hle⟩ := ih (fun i=>cap i.succ) htail
    refine ⟨Fin.cons first tail,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,ht]
      exact Nat.add_sub_of_le (min_le_left _ _)
    · intro i
      refine Fin.cases ?_ (fun i=>?_) i
      · exact min_le_right _ _
      · exact hle i

/-- Exact row budget for a period k*m+1 using k physical equations.
At most h%k equations are singleton rows. Shortening widths is valid
because each local witness is restricted, not its row set. -/
theorem unit_remainder_period_budget1550 {r h m k : ℕ}
    (hk : 0<k) (hbudget : k*r≤(k*m+1)*h) :
    ∃ q : ℕ,∃ w rows : Fin q→ℕ,
      (∑ t,w t=r) ∧ (∑ t,rows t=h) ∧
      ∀ t,(w t≤m ∧ rows t=1) ∨ (w t≤k*m+1 ∧ rows t=k) := by
  let H := h/k
  let J := h%k
  have hJ : J<k := Nat.mod_lt _ hk
  have hH : k*H+J=h := by
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div h k)
  let cap : Fin (H+J)→ℕ := Fin.addCases (fun _ : Fin H=>k*m+1) (fun _ : Fin J=>m)
  let rows : Fin (H+J)→ℕ := Fin.addCases (fun _ : Fin H=>k) (fun _ : Fin J=>1)
  have hc : (∑ t,cap t)=H*(k*m+1)+J*m := by
    rw [Fin.sum_univ_add]
    simp [cap,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hrows : ∑ t,rows t=h := by
    rw [Fin.sum_univ_add]
    simp only [rows,Fin.addCases_left,Fin.addCases_right,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    simpa only [Nat.mul_comm H k] using hH
  have hid : k*(H*(k*m+1)+J*m)+J=(k*m+1)*h := by
    rw [←hH]
    ring
  have hcap : r≤∑ t,cap t := by
    rw [hc]
    by_contra! hbad
    have hs : (H*(k*m+1)+J*m)+1≤r := hbad
    have h' := Nat.mul_le_mul_left k hs
    rw [Nat.mul_add,mul_one] at h'
    have hb : k*r≤k*(H*(k*m+1)+J*m)+J := by rwa [hid]
    exact (not_le_of_gt hJ) (Nat.le_of_add_le_add_left (h'.trans hb))
  obtain ⟨w,hw,hle⟩ := allocate_widths1550 cap hcap
  refine ⟨H+J,w,rows,hw,hrows,?_⟩
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · right
    refine ⟨?_,?_⟩
    · simpa [cap] using hle (Fin.castAdd J j)
    · simp [rows]
  · left
    refine ⟨?_,?_⟩
    · simpa [cap] using hle (Fin.natAdd H j)
    · simp [rows]

#print axioms unit_remainder_period_budget1550
end RectangularH3.AxisGraph
