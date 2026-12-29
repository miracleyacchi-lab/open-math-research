import Slots724
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 90000
variable {a b E : ℕ}

/-- A column of height 14 or 15 may have to buy D additional cells. -/
def strip725 (m n N : ℕ) : Prop :=
  let D:=7*m-N
  let A:=n-37
  N≤7*m ∧ 41+D≤n ∧ 19*D≤5*m ∧ 81+5*n+14*D≤m*A ∧ 12*A+(A+6)*7+19*D<m*A+(A-1)
instance (m n N : ℕ) : Decidable (strip725 m n N) := by unfold strip725;dsimp only;infer_instance
def buy725 (a b E : ℕ) : Prop :=
  48≤a ∧ 48≤b ∧ b≤82 ∧ (E+9)/b+1=15 ∧
    strip725 (a-10) (b-1) (E+10-15-(b-1)*9) ∧ strip725 (a-10) (b-1) (E+10-14-(b-1)*9)
instance (a b E : ℕ) : Decidable (buy725 a b E) := by unfold buy725;infer_instance

theorem offer725 (fit:buy725 a b E) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=E+10 ∧ (∀i,0<q i) ∧ Plan a b 9 q := by
  obtain ⟨ha,hb,small,hd,h15,h14⟩:=fit
  obtain ⟨q,qt,height⟩:=heights b E 9 (by omega)
  rw [hd] at height
  have bounds (i:Fin b) : 14≤q i ∧ q i≤15:=by have :=height i;omega
  refine ⟨q,qt,fun i=>by have :=bounds i;omega,?_⟩
  intro ell
  let s:=univ.erase ell
  let n:=b-1
  let m:=a-10
  let A:=n-37
  let N:=E+10-q ell-n*9
  have sc : s.card=n:=by unfold s n;rw [card_erase_of_mem (mem_univ _),card_fin]
  have goal : strip725 m n N:=by
    unfold N
    rcases height ell with h|h
    · rw [h];exact h15
    rw [h];exact h14
  have qv : ∑ i∈s,(q i-9)=N:=by
    have e : ∑ i∈s,(q i-9+9)=∑ i∈s,q i:=sum_congr rfl (fun i _=>Nat.sub_add_cancel (by have :=bounds i;omega))
    rw [sum_add_distrib,sum_const,sc,smul_eq_mul] at e
    have v : (∑ i∈s,q i)+q ell=E+10:=(sum_erase_add _ _ (mem_univ ell)).trans qt
    unfold N;omega
  obtain ⟨v,lower,few,budget,price⟩:=goal
  obtain ⟨p,V,O,po,sp,col,row⟩:=slots724 (A:=A) (m:=m) s sc q bounds (by omega) (by omega) lower
    (by omega) few budget price (by omega)
  let U:Mat b m:=fun i=>(V i ∪ O i)ᶜ
  have pe:p ell=0:=po ell (by simp [s])
  refine ⟨p,Function.update U ell ∅,Function.update V ell ∅,pe,by simp,by simp,?_,?_,?_⟩
  · rw [←sum_erase_add _ _ (mem_univ ell),pe,sp]
  · intro t
    rw [eraseLoad,eraseLoad]
    change q ell*(9-load s V t)≤load s U t
    have z:=minusLoad s V O t (fun i hi=>(row i hi).1)
    change load s U t+_+_=s.card at z
    obtain ⟨vt,ot⟩:=col t
    rw [vt]
    have :=bounds ell
    omega
  intro i hi
  rw [Function.update_of_ne hi,Function.update_of_ne hi]
  obtain ⟨dis,pi,typ⟩:=row i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have u : (U i).card+(V i).card+(O i).card=m:=by
    have k:=card_union_of_disjoint dis.symm
    have l:=card_le_univ (V i ∪ O i)
    rw [Fintype.card_fin] at l
    unfold U;rw [card_compl,Fintype.card_fin];omega
  have qi:=bounds i
  have ql:=bounds ell
  refine ⟨disjoint_left.mpr (fun t e w=>mem_compl.mp e (mem_union.mpr (.inl w))),by omega,by omega,by omega,by omega,?_⟩
  rcases typ with typ|typ
  · rw [show 9+1+(V i).card-q i=1 by omega,Nat.one_mul];omega
  rw [show 9+1+(V i).card-q i=2 by omega];omega
#print axioms offer725
end RectangularH3.Upper.Move
