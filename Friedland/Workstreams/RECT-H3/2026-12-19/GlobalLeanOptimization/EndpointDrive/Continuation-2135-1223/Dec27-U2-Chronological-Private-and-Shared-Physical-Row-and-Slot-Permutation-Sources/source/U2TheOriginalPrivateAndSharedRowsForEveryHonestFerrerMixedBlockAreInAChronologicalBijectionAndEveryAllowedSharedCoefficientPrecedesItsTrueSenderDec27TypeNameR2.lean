import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale
noncomputable section
/-- Consecutive rows of each owner are its p dedicated receivers, then its
sender. The other y positions are the physically distinct shared receivers.
The same original ordinal controls every admissible prefix. Includes y=0
without an arbitrary fictitious shared row. -/
theorem u2_all_the_actual_shared_and_private_original_rows_form_one_bijection_and_the_shared_prefix_precedes_each_owners_entire_private_block_exactly_dec27
 (x y p : ℕ) (hx : 0<x) :
 let B := fun i:Fin x => ((i.val+1)*y+(x-1))/x
 let H := fun j:Fin y => j.val*x/y
 ∃ row : ((Fin x × Fin (p+1)) ⊕ Fin y) ≃ Fin (x*(p+1)+y),
   (∀i u,(row (.inl (i,u))).val=i.val*(p+1)+B i+u.val) ∧
   (∀j,(row (.inr j)).val=j.val+H j*(p+1)) ∧
   (∀i u j,row (.inr j)<row (.inl (i,u)) ↔ j.val<B i) := by
 classical
 intro B H
 have bp(i:Fin x):B i≤y:=by
   apply Nat.le_of_lt_succ
   apply (Nat.div_lt_iff_lt_mul hx).2
   have q:=Nat.mul_le_mul_right y i.isLt
   rw [Nat.succ_mul y x, Nat.mul_comm y x]
   change ((i.val+1)*y+(x-1)) < x*y+x
   omega
 have hp(j:Fin y):H j<x:=by
   have hy:0<y:=Nat.zero_lt_of_lt j.isLt
   apply (Nat.div_lt_iff_lt_mul hy).2
   simpa only [Nat.mul_comm x y] using Nat.mul_lt_mul_of_pos_right j.isLt hx
 have hm:Monotone H:=by
   intro j j' h
   exact Nat.div_le_div_right (Nat.mul_le_mul_right x h)
 have bm:Monotone B:=by
   intro i i' h
   exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.succ_le_succ h)) _)
 have prefix(i:Fin x)(j:Fin y):j.val<B i ↔ H j≤i.val:=by
   have hy:0<y:=Nat.zero_lt_of_lt j.isLt
   have step:j.val+1≤B i ↔ (j.val+1)*x≤(i.val+1)*y+(x-1) :=
     Nat.le_div_iff_mul_le hx
   have step':H j < i.val+1 ↔ j.val*x < (i.val+1)*y :=
     Nat.div_lt_iff_lt_mul hy
   rw [Nat.add_mul,Nat.one_mul] at step
   omega
 let F : ((Fin x × Fin (p+1)) ⊕ Fin y) → Fin (x*(p+1)+y) := Sum.elim
   (fun ⟨i,u⟩=>⟨i.val*(p+1)+B i+u.val,by
     have l:=Nat.mul_le_mul_right (p+1) i.isLt;rw [Nat.succ_mul] at l
     have :=bp i;have :=u.isLt;omega⟩)
   (fun j=>⟨j.val+H j*(p+1),by
     have h:=Nat.mul_le_mul_right (p+1) (Nat.le_of_lt (hp j));have :=j.isLt;omega⟩)
 have bb(i i':Fin x)(u u':Fin (p+1))(hi:i<i'):
     F (.inl (i,u))<F (.inl (i',u')) := by
   change i.val*(p+1)+B i+u.val<i'.val*(p+1)+B i'+u'.val
   have l:=Nat.mul_le_mul_right (p+1) hi;rw [Nat.succ_mul] at l
   have :=bm (le_of_lt hi);have :=u.isLt;omega
 have ss(j j':Fin y)(hj:j<j'):F (.inr j)<F (.inr j'):=by
   change j.val+H j*(p+1)<j'.val+H j'*(p+1)
   have :=Nat.mul_le_mul_right (p+1) (hm (le_of_lt hj))
   change j.val<j'.val at hj
   omega
 have sb(i:Fin x)(u:Fin (p+1))(j:Fin y)(hj:j.val<B i):
     F (.inr j)<F (.inl (i,u)):=by
   change j.val+H j*(p+1)<i.val*(p+1)+B i+u.val
   have :=Nat.mul_le_mul_right (p+1) ((prefix i j).mp hj)
   omega
 have bs(i:Fin x)(u:Fin (p+1))(j:Fin y)(hj:¬j.val<B i):
     F (.inl (i,u))<F (.inr j):=by
   have hi:i.val+1≤H j:=by have :=(prefix i j).not.mp hj;omega
   have l:=Nat.mul_le_mul_right (p+1) hi;rw [Nat.succ_mul] at l
   change i.val*(p+1)+B i+u.val<j.val+H j*(p+1)
   have :=u.isLt;omega
 have neq(i:Fin x)(u:Fin (p+1))(j:Fin y):F (.inl (i,u))≠F (.inr j):=by
   by_cases h:j.val<B i
   · exact (sb i u j h).ne'
   · exact (bs i u j h).ne
 have inj:Function.Injective F:=by
   rintro (⟨i,u⟩|j) (⟨i',u'⟩|j') e
   · obtain h|h|h:=lt_trichotomy i i'
     · exact False.elim ((bb i i' u u' h).ne e)
     · subst i'
       have eq:=congrArg Fin.val e
       change i.val*(p+1)+B i+u.val=i.val*(p+1)+B i+u'.val at eq
       have hu:u=u':=Fin.ext (by omega)
       cases hu;rfl
     · exact False.elim ((bb i' i u' u h).ne' e)
   · exact False.elim (neq i u j' e)
   · exact False.elim (neq i' u' j e.symm)
   · obtain h|h|h:=lt_trichotomy j j'
     · exact False.elim ((ss j j' h).ne e)
     · cases h;rfl
     · exact False.elim ((ss j' j h).ne' e)
 have equicard:Fintype.card ((Fin x × Fin (p+1)) ⊕ Fin y)=Fintype.card (Fin (x*(p+1)+y)):=by simp
 let row:=Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨inj,equicard⟩)
 refine ⟨row,fun _ _=>rfl,fun _=>rfl,?_⟩
 intro i u j
 change F (.inr j)<F (.inl (i,u)) ↔ j.val<B i
 exact ⟨fun h=>by by_contra miss;exact (not_lt_of_ge (le_of_lt (bs i u j miss))) h,sb i u j⟩
end
end RectangularH3.Gale
