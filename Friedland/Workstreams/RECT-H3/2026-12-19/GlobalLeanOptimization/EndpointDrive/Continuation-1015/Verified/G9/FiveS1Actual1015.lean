import FourS1Actual0933
namespace RectangularH3.Five.S1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def pairX (σ : Equiv.Perm J) (t : J→ℂ) (p : J×Fin 4) : Fin 5→ℂ :=
 Fin.lastCases (![0,0,0,-t p.1,1]) (fun l : Fin 3 =>
   Fin.lastCases 0 (RectangularH3.Four.S1.pairX σ t (p.1,l))) p.2
def pairY (p : J×Fin 4) : J⊕Unit→ℂ
 | .inl k => if k=p.1 then 1 else 0
 | .inr _ => (p.2.val : ℂ)

variable (σ : Equiv.Perm J) (t : J→ℂ)
variable {j : J} {F : J⊕Unit→Fin 5→ℂ}
omit [Fintype J] [DecidableEq J] in
private theorem restrict_dot1015 (p : J×Fin 3) (k : J⊕Unit) :
    (∑ i : Fin 5,pairX σ t (p.1,p.2.castSucc) i * F k i)=
     ∑ i : Fin 4,RectangularH3.Four.S1.pairX σ t p i * F k i.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp only [pairX,Fin.lastCases_castSucc,Fin.lastCases_last,zero_mul,add_zero]
theorem restrict_ann1015 (H : Ann (pairX σ t) pairY (j,0) F) :
 Ann (RectangularH3.Four.S1.pairX σ t) RectangularH3.Four.S1.pairY (j,0)
   (fun k i => F k i.castSucc) := by
 constructor
 · intro p
   have h := H.1 (p.1,p.2.castSucc)
   simp_rw [restrict_dot1015 σ t p] at h
   simpa [pairY,RectangularH3.Four.S1.pairY] using h
 · constructor
   · intro i
     have h := H.2.1 i.castSucc
     simpa [pairY,RectangularH3.Four.S1.pairY] using h
   · intro k
     exact (restrict_dot1015 (F:=F) σ t (j,0) k) ▸ (show
       ∑ i : Fin 5,pairX σ t (j,(0:Fin 3).castSucc) i*F k i=0 from H.2.2 k)

theorem extra_radial1015 (H : Ann (pairX σ t) pairY (j,0) F) (k : J) :
 F (.inl k) 4-t k*F (.inl k) 3+
   3*(F (.inr ()) 4-t k*F (.inr ()) 3)=0 := by
 have h := H.1 (k,Fin.last 3)
 have hQ (u : J⊕Unit) : (∑ i : Fin 5,pairX σ t (k,Fin.last 3) i*F u i)=
     F u 4-t k*F u 3 := by
   rw [show pairX σ t (k,Fin.last 3)=![0,0,0,-t k,1] by simp only [pairX,Fin.lastCases_last]]
   simp [Fin.sum_univ_succ]
   ring
 simp_rw [hQ] at h
 simpa [pairY,Fintype.sum_sum_type,ite_mul] using h

theorem selected_ann_support1015
 (hti : Function.Injective t) (htnz : ∀ i,t i≠0)
 (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i)
 (H : Ann (pairX σ t) pairY (j,0) F) (k : J⊕Unit) (hk : k≠.inl (σ j)) : F k=0 := by
 let F' : J⊕Unit→Fin 4→ℂ := fun k i=>F k i.castSucc
 have hOld : Ann (RectangularH3.Four.S1.pairX σ t) RectangularH3.Four.S1.pairY (j,0) F' :=
   restrict_ann1015 σ t H
 have hStar := RectangularH3.Four.S1.selected_last_zero0933 σ t hti htnz hmove hcycle hOld
 have hStar3 : F (.inr ()) 3=0 := congrFun hStar 3
 have hrow : F (.inl j)=0 := by
   funext i
   simpa [pairY,Fintype.sum_sum_type,ite_mul] using H.2.1 i
 have hrad := extra_radial1015 σ t H j
 rw [hrow,hStar3] at hrad
 have hStar4 : F (.inr ()) 4=0 := by
   simp at hrad
   exact hrad
 have hOldk := RectangularH3.Four.S1.selected_ann_support0933 σ t hti htnz hmove hcycle hOld k hk
 have h4 : F k 4=0 := by
   rcases k with k|u
   · have h3 : F (.inl k) 3=0 := congrFun hOldk 3
     have hh := extra_radial1015 σ t H k
     simpa [h3,hStar3,hStar4] using hh
   · cases u
     exact hStar4
 funext i
 refine Fin.lastCases ?_ (fun l : Fin 4=>?_) i
 · exact h4
 · exact congrFun hOldk l

theorem selected_gale1015
 (hti : Function.Injective t) (htnz : ∀ i,t i≠0)
 (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i) :
 GaleDirect (fun j : J=>(j,(0:Fin 4))) (fun (_ : Fin 1) (_ : J)=>1) (pairX σ t) pairY := by
 intro F hF hsum j
 funext k i
 by_cases hk : k=.inl (σ j)
 · subst k
   have hh := hsum 0 (.inl (σ j)) i
   rw [Finset.sum_eq_single j] at hh
   · simpa using hh
   · intro p _ hne
     have hn : (Sum.inl (σ j) : J⊕Unit)≠.inl (σ p) := by
       intro h
       exact hne (σ.injective (Sum.inl.inj h)).symm
     rw [selected_ann_support1015 σ t hti htnz hmove hcycle (hF p) _ hn]
     simp
   · simp
 · rw [selected_ann_support1015 σ t hti htnz hmove hcycle (hF j) k hk]
   rfl
#print axioms restrict_ann1015
#print axioms extra_radial1015
#print axioms selected_ann_support1015
#print axioms selected_gale1015
end RectangularH3.Five.S1
