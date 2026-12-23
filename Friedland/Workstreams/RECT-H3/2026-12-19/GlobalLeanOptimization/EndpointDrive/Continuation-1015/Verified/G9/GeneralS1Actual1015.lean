import FourS1Actual0933
namespace RectangularH3.GeneralS1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def ownerY {q : ℕ} (p : J×Fin q) : J⊕Unit→ℂ
 | .inl k => if k=p.1 then 1 else 0
 | .inr _ => (p.2.val : ℂ)

def OwnerSupport {q : ℕ} (hq : 0<q) (σ : Equiv.Perm J) (x : J×Fin q→Fin (q+1)→ℂ) : Prop :=
 ∀ (j : J) (F : J⊕Unit→Fin (q+1)→ℂ), (H : Ann x ownerY (j,⟨0,by omega⟩) F) →
      ∀ k : J⊕Unit, k≠.inl (σ j) → F k=0

def extendX {q : ℕ} (x : J×Fin q→Fin (q+1)→ℂ) (p : J×Fin (q+1)) : Fin (q+2)→ℂ :=
 Fin.lastCases (Fin.lastCases 1 (fun _ : Fin (q+1)=>0))
   (fun l : Fin q=>Fin.lastCases 0 (x (p.1,l))) p.2

omit [Fintype J] [DecidableEq J] in
private theorem restrict_dot1015 {q : ℕ}
 (x : J×Fin q→Fin (q+1)→ℂ)
 (F : J⊕Unit→Fin (q+2)→ℂ) (p : J×Fin q) (k : J⊕Unit) :
 (∑ i : Fin (q+2),extendX x (p.1,p.2.castSucc) i*F k i)=
 ∑ i : Fin (q+1),x p i*F k i.castSucc := by
 rw [Fin.sum_univ_castSucc]
 simp only [extendX,Fin.lastCases_castSucc,Fin.lastCases_last,zero_mul,add_zero]

theorem restrict_ann1015 {q : ℕ} (hq : 0<q) (x : J×Fin q→Fin (q+1)→ℂ)
 {j : J} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (extendX x) ownerY (j,0) F) :
 Ann x ownerY (j,⟨0,hq⟩) (fun k i=>F k i.castSucc) := by
 constructor
 · intro p
   have h := H.1 (p.1,p.2.castSucc)
   simp_rw [restrict_dot1015 x F p] at h
   simpa [ownerY] using h
 · constructor
   · intro i
     simpa [ownerY] using H.2.1 i.castSucc
   · intro k
     exact (restrict_dot1015 x F (j,⟨0,hq⟩) k) ▸ (show
       ∑ i : Fin (q+2),extendX x (j,(⟨0,hq⟩:Fin q).castSucc) i*F k i=0 from H.2.2 k)

theorem extra_radial1015 {q : ℕ} (x : J×Fin q→Fin (q+1)→ℂ)
 {j : J} {F : J⊕Unit→Fin (q+2)→ℂ} (H : Ann (extendX x) ownerY (j,0) F) (k : J) :
 F (.inl k) (Fin.last (q+1))+(q:ℂ)*F (.inr ()) (Fin.last (q+1))=0 := by
 have h := H.1 (k,Fin.last q)
 have hQ (u : J⊕Unit) : (∑ i : Fin (q+2),extendX x (k,Fin.last q) i*F u i)=
     F u (Fin.last (q+1)) := by
   rw [Fin.sum_univ_castSucc]
   simp only [extendX,Fin.lastCases_last,Fin.lastCases_castSucc,zero_mul,Finset.sum_const_zero,
     one_mul,zero_add]
 simp_rw [hQ] at h
 simpa [ownerY,Fintype.sum_sum_type,ite_mul] using h

theorem owner_support_extend1015 {q : ℕ} (hq : 0<q) (σ : Equiv.Perm J)
 (x : J×Fin q→Fin (q+1)→ℂ) (hOld : OwnerSupport hq σ x) :
 OwnerSupport (by omega : 0<q+1) σ (extendX x) := by
 intro j F H k hk
 let F' : J⊕Unit→Fin (q+1)→ℂ := fun k i=>F k i.castSucc
 have hRestr : Ann x ownerY (j,⟨0,hq⟩) F' := restrict_ann1015 hq x H
 have hF' := hOld j F' hRestr k hk
 have hrow : F (.inl j)=0 := by
   funext i
   simpa [ownerY,Fintype.sum_sum_type,ite_mul] using H.2.1 i
 have hrad := extra_radial1015 x H j
 rw [hrow] at hrad
 simp only [Pi.zero_apply,zero_add] at hrad
 have hqn : (q:ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
 have hStar := (mul_eq_zero.mp hrad).resolve_left hqn
 have hlast : F k (Fin.last (q+1))=0 := by
   rcases k with k|u
   · simpa [hStar] using extra_radial1015 x H k
   · cases u
     exact hStar
 funext i
 refine Fin.lastCases ?_ (fun l : Fin (q+1)=>?_) i
 · exact hlast
 · exact congrFun hF' l

theorem exists_owner_support1015 {q : ℕ} (hq : 3≤q)
 (σ : Equiv.Perm J) (t : J→ℂ) (hti : Function.Injective t)
 (htnz : ∀ i,t i≠0) (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i) :
 ∃ x : J×Fin q→Fin (q+1)→ℂ, OwnerSupport (by omega : 0<q) σ x := by
 induction q with
 | zero => omega
 | succ q ih =>
   by_cases h : q=2
   · subst q
     refine ⟨RectangularH3.Four.S1.pairX σ t,?_⟩
     intro j F H k hk
     exact RectangularH3.Four.S1.selected_ann_support0933 σ t hti htnz hmove hcycle H k hk
   · obtain ⟨x,hx⟩ := ih (by omega)
     exact ⟨extendX x,owner_support_extend1015 (by omega) σ x hx⟩

theorem gale_of_owner_support1015 {q : ℕ} (hq : 0<q) (σ : Equiv.Perm J)
 (x : J×Fin q→Fin (q+1)→ℂ) (h : OwnerSupport hq σ x) :
 GaleDirect (fun j : J=>(j,(⟨0,hq⟩:Fin q))) (fun (_ : Fin 1) (_ : J)=>1) x ownerY := by
 intro F hF hsum j
 funext k i
 by_cases hk : k=.inl (σ j)
 · subst k
   have hh := hsum 0 (.inl (σ j)) i
   rw [Finset.sum_eq_single j] at hh
   · simpa using hh
   · intro p _ hne
     have hn : (Sum.inl (σ j) : J⊕Unit)≠.inl (σ p) := by
       intro he
       exact hne (σ.injective (Sum.inl.inj he)).symm
     rw [h p (F p) (hF p) _ hn]
     simp
   · simp
 · rw [h j (F j) (hF j) k hk]
   rfl
#print axioms restrict_ann1015
#print axioms extra_radial1015
#print axioms owner_support_extend1015
#print axioms exists_owner_support1015
#print axioms gale_of_owner_support1015
end RectangularH3.GeneralS1
