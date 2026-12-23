import GeneralS1Bent1059

namespace RectangularH3.GeneralS1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def ExtraProfile1059 {q : ℕ} (hq : 1<q) (t : J→ℂ)
    (x : J×Fin q→Fin (q+1)→ℂ) : Prop :=
  ∀ j F, Ann x ownerY (j,⟨1,hq⟩) F →
    (∀ i, F (.inr ()) i=F (.inr ()) 0*(t j)^i.val) ∧
    (F (.inr ())=0→F=0)

theorem bent_owner_support1059 {q : ℕ} (hq : 0<q) (σ : Equiv.Perm J)
    (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
    (h : OwnerSupport hq σ x) :
    OwnerSupport (by omega : 0<q+1) σ (bentX t x) := by
  intro j F H k hk
  let p : J×Fin q := (j,⟨0,hq⟩)
  have H' : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F := H
  have hold:=bent_restrict_ann1059 t x H'
  have hs := h j _ hold (.inr ()) (by simp)
  have hs' : ∀ i : Fin (q+1),F (.inr ()) i.castSucc=0 := fun i=>congrFun hs i
  rcases k with k|u
  · apply bent_column_zero1059 t x H' hs' k
    intro i
    exact congrFun (h j _ hold (.inl k) hk) i
  · cases u
    have hlast:=bent_star_recurrence1059 t x H'
    rw [hs'] at hlast
    simp at hlast
    funext i
    refine Fin.lastCases ?_ (fun z=>?_) i
    · exact hlast
    · exact hs' z

theorem bent_extra_profile1059 {q : ℕ} (hq : 1<q) (t : J→ℂ)
    (x : J×Fin q→Fin (q+1)→ℂ) (h : ExtraProfile1059 hq t x) :
    ExtraProfile1059 (by omega : 1<q+1) t (bentX t x) := by
  intro j F H
  let p : J×Fin q := (j,⟨1,hq⟩)
  have H' : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F := H
  have hold:=bent_restrict_ann1059 t x H'
  obtain ⟨hm,hz⟩ := h j _ hold
  change (∀ i : Fin (q+1),F (.inr ()) i.castSucc=F (.inr ()) 0*(t j)^i.val) at hm
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun z=>?_) i
    · have hlast := bent_star_recurrence1059 t x H'
      change F (.inr ()) (Fin.last (q+1))=t j*F (.inr ()) (Fin.last q).castSucc at hlast
      rw [hlast,hm]
      simp only [Fin.val_last,pow_succ]
      ring
    · exact hm z
  · intro hStar
    have hStar' : (fun i : Fin (q+1)=>F (.inr ()) i.castSucc)=0 := by rw [hStar]; rfl
    have hOld:=hz hStar'
    funext k
    rcases k with k|u
    · apply bent_column_zero1059 t x H' (fun i=>congrFun hStar i.castSucc) k
      intro i
      exact congrFun (congrFun hOld (.inl k)) i
    · cases u
      exact hStar

theorem exists_bent_profiles1059 {q : ℕ} (hq : 3≤q)
    (σ : Equiv.Perm J) (t : J→ℂ)
    (hti : Function.Injective t) (htnz : ∀ i,t i≠0)
    (hmove : ∀ i,σ i≠i) (hcycle : ∀ i,σ i≠σ.symm i) :
    ∃ x : J×Fin q→Fin (q+1)→ℂ,
      OwnerSupport (by omega : 0<q) σ x ∧ ExtraProfile1059 (by omega : 1<q) t x := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq2:q=2
    · subst q
      refine ⟨RectangularH3.Four.S1.pairX σ t,?_,?_⟩
      · intro j F H k hk
        exact RectangularH3.Four.S1.selected_ann_support0933 σ t hti htnz hmove hcycle H k hk
      · intro j F H
        have hm:=RectangularH3.Four.S1.extra_star_moment1015 σ t hti hcycle H
        constructor
        · intro i
          rw [hm]
          fin_cases i <;> simp [RectangularH3.Four.S1.moment]
        · exact RectangularH3.Four.S1.extra_star_zero1015 σ t hti htnz hcycle H
    · obtain ⟨x,ho,he⟩:=ih (by omega)
      exact ⟨bentX t x,bent_owner_support1059 (by omega) σ t x ho,
        bent_extra_profile1059 (by omega) t x he⟩

#print axioms bent_owner_support1059
#print axioms bent_extra_profile1059
#print axioms exists_bent_profiles1059
end RectangularH3.GeneralS1
