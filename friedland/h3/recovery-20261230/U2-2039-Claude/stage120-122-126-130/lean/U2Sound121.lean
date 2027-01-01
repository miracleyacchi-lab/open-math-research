import U2Bare120
import U2All118
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
open Pack77
namespace Num120
variable {P h Q e x W n:ℕ}

theorem any121 {u:ℕ→Bool} (ok:anyV u n=true):
    ∃v,v<n ∧ u v=true:=by
  induction n with
  | zero=>simp [anyV] at ok
  | succ n ih=>
    rw [anyV,Bool.or_eq_true] at ok
    rcases ok with hv|prev
    · exact ⟨n,by omega,hv⟩
    obtain ⟨t,lt,ht⟩:=ih prev
    exact ⟨t,by omega,ht⟩

theorem all121 {u:ℕ→Bool} (ok:allV u n=true) {i:ℕ} (lt:i<n):u i=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [allV,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|low
    · exact ok.2
    exact ih ok.1 low

theorem sum121 (u:ℕ→ℕ) (n:ℕ):
    sumV u n=∑i:Fin n,u i.val:=by
  induction n with
  | zero=>simp [sumV]
  | succ n ih=>
    rw [Fin.sum_univ_castSucc,sumV,ih]
    rfl

theorem leaf121 (ok:leaf P h Q e x l W=true):
    H91 P h Q e x l 0 0 ≤ W:=by
  have goal:x*l-W≤J87 P h Q e x l:=by
    simp only [leaf,Bool.or_eq_true,decide_eq_true_eq] at ok
    unfold J87
    rcases ok with (((zero|eq)|r)|c)|g
    · rw [zero];exact Nat.zero_le _
    · obtain ⟨a,b,c,d,t⟩:=eq
      apply le_max_of_le_right
      apply le_max_of_le_right
      rw [if_pos ⟨a,b,c,d⟩]
      exact le_min (Nat.sub_le _ _) t
    · obtain ⟨v,hv,ev⟩:=any121 r
      rw [decide_eq_true_eq] at ev
      apply le_max_of_le_left
      apply le_max_of_le_left
      unfold rows87
      exact ev.trans (Finset.le_sup (f:=fun k=>Abound k l P (h+1)+Abound (x-k) l Q (e+1))
        (Finset.mem_range.mpr hv))
    · obtain ⟨v,hv,ev⟩:=any121 c
      rw [decide_eq_true_eq] at ev
      apply le_max_of_le_left
      apply le_max_of_le_right
      unfold cols87
      exact ev.trans (Finset.le_sup (f:=fun k=>Abound x k P (h+1)+Abound x (l-k) Q (e+1))
        (Finset.mem_range.mpr hv))
    obtain ⟨v,hv,ev⟩:=any121 g
    rw [decide_eq_true_eq] at ev
    apply le_max_of_le_right
    apply le_max_of_le_left
    unfold common87
    exact ev.trans (Finset.le_sup (f:=fun k=>merged84 P h Q e k (x-1-k) l)
        (Finset.mem_range.mpr hv))
  have z:x*l-W≤gain91 P h Q e x l 0 0:=le_max_of_le_left goal
  unfold H91
  omega

theorem test121 (M F:ℕ→ℕ) (keep:ℕ→Bool) (ok:test P h Q e l M F n x W=true):
    H91 P h Q e (x-sumV (fun i=>if keep i then F i else 0) n) l 0 0≤
      W+sumV (fun i=>if keep i then 0 else M i) n:=by
  induction n generalizing x W with
  | zero=>
    rw [test] at ok
    simpa only [sumV,Nat.sub_zero,Nat.add_zero] using leaf121 ok
  | succ n ih=>
    rw [test] at ok
    split at ok
    · rename_i le
      unfold H91
      exact (Nat.sub_le _ _).trans (((Nat.mul_le_mul_right l (Nat.sub_le x _)).trans le).trans
        (Nat.le_add_right _ _))
    rw [sumV,sumV]
    split at ok
    · rename_i both
      obtain ⟨a,b⟩:=both
      simp only [a,b,ite_self,Nat.add_zero]
      exact ih ok
    rw [Bool.and_eq_true] at ok
    cases keep n
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      have r:=ih ok.1
      rwa [Nat.add_right_comm W (M n),Nat.add_assoc] at r
    simp only [if_true,Nat.add_zero]
    rw [Nat.add_comm _ (F n),←Nat.sub_sub]
    exact ih ok.2

#print axioms leaf121
#print axioms test121
end Num120
end
end RectangularH3.U2Jan
