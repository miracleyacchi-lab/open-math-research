import GeneralS1Actual1015
import FourS1Expanded1015
namespace RectangularH3.GeneralS1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def liftSelected {q : ℕ} {S : Type*} (s : S↪J×Fin q) : S↪J×Fin (q+1) :=
 ⟨fun j=>( (s j).1,(s j).2.castSucc), by
  intro i j h
  apply s.injective
  exact Prod.ext (congrArg (fun p : J×Fin (q+1)=>p.1) h) (Fin.ext (congrArg (fun p : J×Fin (q+1)=>p.2.val) h))⟩

omit [Fintype J] [DecidableEq J] in
private theorem lift_dot1015 {q : ℕ}
 (x : J×Fin q→Fin (q+1)→ℂ)
 (F : J⊕Unit→Fin (q+2)→ℂ) (p : J×Fin q) (k : J⊕Unit) :
 (∑ i : Fin (q+2),extendX x (p.1,p.2.castSucc) i*F k i)=
 ∑ i : Fin (q+1),x p i*F k i.castSucc := by
 rw [Fin.sum_univ_castSucc]
 simp only [extendX,Fin.lastCases_castSucc,Fin.lastCases_last,zero_mul,add_zero]

theorem lift_ann1015 {q : ℕ} (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (extendX x) ownerY (p.1,p.2.castSucc) F) :
 Ann x ownerY p (fun k i=>F k i.castSucc) := by
 constructor
 · intro p'
   have h:=H.1 (p'.1,p'.2.castSucc)
   simp_rw [lift_dot1015 x F p'] at h
   simpa [ownerY] using h
 · constructor
   · intro i
     simpa [ownerY] using H.2.1 i.castSucc
   · intro k
     exact (lift_dot1015 x F p k) ▸ H.2.2 k

theorem lift_ann_last_zero1015 {q : ℕ} (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (extendX x) ownerY (p.1,p.2.castSucc) F) :
 ∀ k, F k (Fin.last (q+1))=0 := by
 have hRad (k : J) : F (.inl k) (Fin.last (q+1))+(q:ℂ)*F (.inr ()) (Fin.last (q+1))=0 := by
   have h := H.1 (k,Fin.last q)
   have hQ (u : J⊕Unit) : (∑ i : Fin (q+2),extendX x (k,Fin.last q) i*F u i)=F u (Fin.last (q+1)) := by
     rw [Fin.sum_univ_castSucc]
     simp only [extendX,Fin.lastCases_last,Fin.lastCases_castSucc,zero_mul,Finset.sum_const_zero,one_mul,zero_add]
   simp_rw [hQ] at h
   simpa [ownerY,Fintype.sum_sum_type,ite_mul] using h
 have hSel : F (.inl p.1) (Fin.last (q+1))+(p.2.val:ℂ)*F (.inr ()) (Fin.last (q+1))=0 := by
   simpa [ownerY,Fintype.sum_sum_type,ite_mul] using H.2.1 (Fin.last (q+1))
 have hProd : ((q:ℂ)-(p.2.val:ℂ))*F (.inr ()) (Fin.last (q+1))=0 := by linear_combination hRad p.1-hSel
 have hne : (q:ℂ)≠(p.2.val:ℂ) := by
   intro hh
   have he : q=p.2.val := by exact_mod_cast hh
   have hl := p.2.isLt
   omega
 have hz := (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hne)
 intro k
 rcases k with k|u
 · simpa [hz] using hRad k
 · cases u
   exact hz

theorem lift_gale1015 {q : ℕ} {S U : Type*} [Fintype S]
 (s : S↪J×Fin q) (L : U→S→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 (h : GaleDirect s L x ownerY) :
 GaleDirect (liftSelected s) L (extendX x) ownerY := by
 intro F hF hsum j
 let F' (t : S) (k : J⊕Unit) (i : Fin (q+1)) := F t k i.castSucc
 have hOld : ∀ t,Ann x ownerY (s t) (F' t) := fun t=>lift_ann1015 x (hF t)
 have hOldZero := h F' hOld (fun r k i=>hsum r k i.castSucc) j
 funext k i
 refine Fin.lastCases ?_ (fun l : Fin (q+1)=>?_) i
 · exact lift_ann_last_zero1015 x (hF j) k
 · exact congrFun (congrFun hOldZero k) l

theorem exists_expanded_gale1015 {q : ℕ} (hq : 3≤q)
 (σ : Equiv.Perm J) (t : J→ℂ) (e : Fin 4↪J)
 (hte : ∀ i,t (e i)=(i.val+1:ℕ)) (hti : Function.Injective t)
 (htnz : ∀ i,t i≠0) (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i) :
 ∃ x : J×Fin q→Fin (q+1)→ℂ, ∃ s : J⊕Fin 4↪J×Fin q,
 GaleDirect s (fun (_ : Fin 1) (_ : J⊕Fin 4)=>1) x ownerY := by
 induction q with
 | zero => omega
 | succ q ih =>
   by_cases h : q=2
   · subst q
     exact ⟨RectangularH3.Four.S1.pairX σ t,RectangularH3.Four.S1.expandedLabel e,
       RectangularH3.Four.S1.selected_expanded_gale1015 σ t e hte hti htnz hmove hcycle⟩
   · obtain ⟨x,s,hx⟩:=ih (by omega)
     exact ⟨extendX x,liftSelected s,lift_gale1015 s _ x hx⟩
#print axioms lift_ann1015
#print axioms lift_ann_last_zero1015
#print axioms lift_gale1015
#print axioms exists_expanded_gale1015
end RectangularH3.GeneralS1
