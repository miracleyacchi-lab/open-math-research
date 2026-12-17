import CenteredSumIntervals147
import CenteredPaperChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.Centered.MaskChoice

def desc147 (top len : ℕ) : List ℕ := (List.range len).map (fun j => top-2*j)

theorem desc147_step (top n : ℕ) : desc147 (top+2) (n+1) = (top+2)::desc147 top n := by
  unfold desc147
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Nat.mul_zero,Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  change top+2-2*(i+1)=top-2*i
  omega

def odds147 (d : ℕ) := desc147 (2*d-1) d
def pairOdds147 (d : ℕ) :=
  desc147 (2*d+1) d ++ desc147 (2*d-3) (d-2)

private theorem odds_step147 (d : ℕ) (hd : 1≤d) :
    odds147 (d+1) = (2*d+1)::odds147 d := by
  unfold odds147
  rw [show 2*(d+1)-1 = (2*d-1)+2 by omega, desc147_step]
  congr 1
  omega

private theorem pair_step147 (d : ℕ) (hd : 2≤d) :
    (pairOdds147 (d+1)).Perm ((2*d+3)::(2*d-1)::pairOdds147 d) := by
  unfold pairOdds147
  rw [show 2*(d+1)+1 = (2*d+1)+2 by omega,
    show 2*(d+1)-3 = (2*d-3)+2 by omega,
    show d+1-2 = (d-2)+1 by omega,desc147_step,desc147_step]
  simp only [List.cons_append]
  apply List.Perm.cons
  rw [show 2*d-3+2=2*d-1 by omega]
  exact List.perm_middle

private theorem perm_sum147 {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h <;> simp_all [Nat.add_left_comm]

theorem odds147_sum (d : ℕ) (hd : 4≤d) : (odds147 d).sum = d*d := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+4 := ⟨d-4,by omega⟩
  clear hd
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4 = (n+4)+1 by omega, odds_step147 _ (by omega),List.sum_cons,ih]
    ring

theorem pairOdds147_sum (d : ℕ) (hd : 4≤d) : (pairOdds147 d).sum = 2*d*d := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+4 := ⟨d-4,by omega⟩
  clear hd
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4 = (n+4)+1 by omega, perm_sum147 (pair_step147 (n+4) (by omega)),
      List.sum_cons,List.sum_cons,ih]
    have hh : 2*(n+4)-1 = 2*n+7 := by omega
    rw [hh]
    ring

private theorem odds4_base147 :
    ∀ i : Fin 17, 3≤i.val → i.val≤13 → Has147 (odds147 4) i.val := by decide

private theorem pair4_base147 :
    ∀ i : Fin 33, 5≤i.val → i.val≤27 → Has147 (pairOdds147 4) i.val := by decide

theorem odds147_interval (d : ℕ) (hd : 4≤d) :
    ∀ x, 3≤x → x≤d*d-3 → Has147 (odds147 d) x := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+4 := ⟨d-4,by omega⟩
  clear hd
  induction n with
  | zero =>
    intro x hl hu
    exact odds4_base147 ⟨x,by omega⟩ hl hu
  | succ n ih =>
    intro x hl hu
    let d := n+4
    have h0 : 4≤d := by omega
    have hmul : 4*d≤d*d := Nat.mul_le_mul_right d h0
    have hsize : 3+(2*d+1) ≤ d*d-3+1 := by omega
    have hhu : x≤d*d-3+(2*d+1) := by
      have hd' : 3≤d*d := by omega
      have hs : (d+1)*(d+1)=d*d+(2*d+1) := by ring
      change x≤(d+1)*(d+1)-3 at hu
      omega
    rw [show n+1+4=d+1 by omega,odds_step147 _ (by omega)]
    exact has147_add_interval ih hsize x hl hhu

theorem pairOdds147_interval (d : ℕ) (hd : 4≤d) :
    ∀ x, 5≤x → x≤2*d*d-5 → Has147 (pairOdds147 d) x := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+4 := ⟨d-4,by omega⟩
  clear hd
  induction n with
  | zero =>
    intro x hl hu
    exact pair4_base147 ⟨x,by omega⟩ hl hu
  | succ n ih =>
    intro x hl hu
    let d := n+4
    have h0 : 4≤d := by omega
    have hmul : 4*d≤d*d := Nat.mul_le_mul_right d h0
    have hb : 8*d≤2*d*d := by
      rw [show 2*d*d=2*(d*d) by ring]
      omega
    have hsize : 5+(2*d-1) ≤ 2*d*d-5+1 := by omega
    have hsize' : 5+(2*d+3) ≤ 2*d*d-5+(2*d-1)+1 := by omega
    have hhu : x≤2*d*d-5+(2*d-1)+(2*d+3) := by
      have hd' : 5≤2*d*d := by omega
      have hh : 2*d-1=2*n+7 := by omega
      have hs : 2*(d+1)*(d+1)=2*d*d+(2*n+7)+(2*d+3) := by
        dsimp [d]; ring
      change x≤2*(d+1)*(d+1)-5 at hu
      rw [hh]
      omega
    rw [show n+1+4=d+1 by omega]
    exact (has147_perm (pair_step147 d (by omega)) x).mpr
      (has147_add_interval (has147_add_interval ih hsize) hsize' x hl hhu)

theorem pairOdds147_three (d : ℕ) (hd : 4≤d) : Has147 (pairOdds147 d) 3 := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+4 := ⟨d-4,by omega⟩
  clear hd
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=(n+4)+1 by omega]
    exact (has147_perm (pair_step147 (n+4) (by omega)) 3).mpr
      ((has147_cons _ _ _).mpr (Or.inl ((has147_cons _ _ _).mpr (Or.inl ih))))

theorem pairOdds147_cover (d n : ℕ) (hd : 4≤d)
    (hn : n=0 ∨ n=2*d*d ∨ n=3 ∨ n=2*d*d-3 ∨ (5≤n ∧ n≤2*d*d-5)) :
    Has147 (pairOdds147 d) n := by
  rcases hn with h|h|h|h|h
  · subst n; exact has147_zero _
  · rw [h,←pairOdds147_sum d hd]; exact has147_all_terms _
  · subst n; exact pairOdds147_three d hd
  · rw [h,←pairOdds147_sum d hd]; exact has147_complement (pairOdds147_three d hd)
  · exact pairOdds147_interval d hd n h.1 h.2

#print axioms odds147_interval
#print axioms pairOdds147_cover
end RectangularH3.Centered.MaskChoice
