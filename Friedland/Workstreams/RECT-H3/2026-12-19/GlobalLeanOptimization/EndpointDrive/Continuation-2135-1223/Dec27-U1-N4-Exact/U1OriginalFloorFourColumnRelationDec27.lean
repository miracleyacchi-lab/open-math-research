import M2FloorSupport2135V2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale Module LinearMap
open scoped BigOperators
noncomputable section
private theorem twoDisjointBlocksYieldAnInjection {a b t i j:ℕ}(sep:a+t≤b)
 (eq:(if i<t then a+i else b+(i-t))=(if j<t then a+j else b+(j-t))):i=j:=by
 by_cases u:i<t <;> by_cases v:j<t
 · rw[if_pos u,if_pos v] at eq;omega
 · rw[if_pos u,if_neg v] at eq;omega
 · rw[if_neg u,if_pos v] at eq;omega
 · rw[if_neg u,if_neg v] at eq;omega
theorem n4_four_actual_tail_columns_across_three_new_rows_have_one_true_field_relation_dec27
 {K:Type*}[Field K]{k m p v l:ℕ}(G:Fin k→Fin (k*m+p)→K)(sup:M2FloorSupport2135 k m p G)
 (hk:0<k)(vk:v+3≤k)(len:v*m+p*v/k=l)(after:(v+3)*m+p*(v+3)/k=l+4):
 ∃(A:Fin l↪Fin (k*m+p))(S:Fin 4↪Fin (k*m+p)),
 (∀i j,A i≠S j) ∧ (∀z:Fin k,v≤z.val→∀i,G z (A i)=0) ∧
 ∃w:Fin 4→K,w≠0 ∧ (∀z:Fin k,v≤z.val→∑j,w j*G z (S j)=0):=by
 classical
 let h:=v*m
 let d:=(v+3)*m
 let t:=p*v/k
 let s:=p*(v+3)/k
 have hd:h≤d:=Nat.mul_le_mul_right m (by omega)
 have dn:d≤k*m:=Nat.mul_le_mul_right m vk
 have ts:t≤s:=Nat.div_le_div_right (Nat.mul_le_mul_left p (show v≤v+3 by omega))
 have sp:s≤p:=by calc
   _≤p*k/k:=Nat.div_le_div_right (Nat.mul_le_mul_left p vk)
   _=p:=Nat.mul_div_cancel _ hk
 change h+t=l at len
 change d+s=l+4 at after
 have hd0:h+(d-h)=d:=Nat.add_sub_of_le hd
 let AA(i:Fin l):Fin (k*m+p):=⟨if i.val<h then i.val else k*m+(i.val-h),by split <;>omega⟩
 let SS(i:Fin 4):Fin (k*m+p):=⟨if i.val<d-h then h+i.val else k*m+t+(i.val-(d-h)),by split <;>omega⟩
 let A:Fin l↪Fin (k*m+p):=⟨AA,by
   intro i j eq;apply Fin.ext
   have hi:=congrArg Fin.val eq
   change (if i.val<h then i.val else k*m+(i.val-h))=(if j.val<h then j.val else k*m+(j.val-h)) at hi
   split at hi <;> split at hi <;>omega⟩
 let S:Fin 4↪Fin (k*m+p):=⟨SS,by
   intro i j eq;apply Fin.ext
   have hi:=congrArg Fin.val eq
   change (if i.val<d-h then h+i.val else k*m+t+(i.val-(d-h)))=(if j.val<d-h then h+j.val else k*m+t+(j.val-(d-h))) at hi
   apply twoDisjointBlocksYieldAnInjection (a:=h) (b:=k*m+t) (t:=d-h) _ hi
   rw[hd0];exact dn.trans (Nat.le_add_right _ _)⟩
 have dis(i:Fin l)(j:Fin 4):A i≠S j:=by
   intro eq
   have hi:=congrArg Fin.val eq
   change (if i.val<h then i.val else k*m+(i.val-h))=(if j.val<d-h then h+j.val else k*m+t+(j.val-(d-h))) at hi
   split at hi <;> split at hi <;>omega
 have za(z:Fin k)(q:v≤z.val)(i:Fin l):G z (A i)=0:=by
   by_cases h0:i.val<h
   · apply (sup z _).1
     change (if i.val<h then _ else _)<_;rw[if_pos h0]
     exact lt_of_lt_of_le h0 (Nat.mul_le_mul_right m q)
   · apply (sup z _).2
     · change _≤(if i.val<h then _ else _);rw[if_neg h0];omega
     · change (if i.val<h then _ else _)<_;rw[if_neg h0]
       have h':t≤p*z.val/k:=Nat.div_le_div_right (Nat.mul_le_mul_left p q)
       omega
 have zs(z:Fin k)(q:v+3≤z.val)(i:Fin 4):G z (S i)=0:=by
   by_cases h0:i.val<d-h
   · apply (sup z _).1
     change (if i.val<d-h then _ else _)<_;rw[if_pos h0]
     have h':d≤z.val*m:=Nat.mul_le_mul_right m q
     omega
   · apply (sup z _).2
     · change k*m≤(if i.val<d-h then h+i.val else k*m+t+(i.val-(d-h)));rw[if_neg h0];exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
     · change (if i.val<d-h then _ else _)<_;rw[if_neg h0]
       have h':s≤p*z.val/k:=Nat.div_le_div_right (Nat.mul_le_mul_left p q)
       omega
 let take(i:Fin 3):Fin k:=⟨v+i.val,by omega⟩
 let T:(Fin 4→K)→ₗ[K](Fin 3→K):=LinearMap.pi fun z=>∑j,G (take z) (S j) • (LinearMap.proj j)
 have sm:finrank K (Fin 3→K)<finrank K (Fin 4→K):=by simp
 have nb:LinearMap.ker T≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (K:=K) (V:=Fin 4→K) (V₂:=Fin 3→K) (f:=T) sm
 obtain ⟨w,hw,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot nb
 refine ⟨A,S,dis,za,w,nz,?_⟩
 intro z q
 by_cases late:v+3≤z.val
 · simp only[zs z late,mul_zero,Finset.sum_const_zero]
 · let z':Fin 3:=⟨z.val-v,by omega⟩
   have ez:take z'=z:=Fin.ext (by dsimp[take,z'];omega)
   have ww:=congrFun (show T w=0 from hw) z'
   simpa [T,ez,mul_comm] using ww
#print axioms n4_four_actual_tail_columns_across_three_new_rows_have_one_true_field_relation_dec27
end
end RectangularH3.Backwards107.YearEnd
