import U2CutSize
namespace RectangularH3.U2Jan.Relay.Plan
open Finset Compact
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 28000
set_option Elab.async false
variable {a b : ℕ} (u : Relay.Plan a)
def arc (g j : Fin a) : Prop := j=next59 g ∨ j=A g ∨ j=B g
instance (g j : Fin a) : Decidable (arc g j) := by unfold arc;infer_instance

theorem no_reverse (lo : 7≤a) (hi : a≤8) :
    ∀ g j : Fin a, arc g j → ¬arc j g := by
  interval_cases a <;> decide +kernel

theorem forward (h : u.Link) : arc h.1 (u.target h) := by
  unfold arc target
  split_ifs <;> simp

def sublinks (g j : Fin a) := (univ : Finset (Fin (u.h g))).filter
    (fun x => u.target ⟨g,x,true⟩ = j)
theorem proper (g j : Fin a) (h : 0<u.v g ∧ u.v g<u.h g) :
    (u.sublinks g j).card < u.h g := by
  suffices (u.sublinks g j).card < (univ : Finset (Fin (u.h g))).card by simpa using this
  apply card_lt_card
  refine ⟨subset_univ _,fun weak => ?_⟩
  have at0 := (mem_filter.mp (weak (mem_univ (⟨0,by omega⟩ : Fin (u.h g))))).2
  have atv := (mem_filter.mp (weak (mem_univ (⟨u.v g,h.2⟩ : Fin (u.h g))))).2
  change (if 0<u.v g then A g else B g)=j at at0
  change (if u.v g<u.v g then A g else B g)=j at atv
  rw [if_pos h.1] at at0
  rw [if_neg (lt_irrefl _)] at atv
  exact (u.distinct g).2.2.2.2.2.1 (atv.trans at0.symm)

theorem directed (g j : Fin a) (no : ¬arc j g)
    (h : 0<u.v g ∧ u.v g<u.h g)
    (wide : b+u.h g=u.M g+u.M (next59 g))
    (size : u.M (next59 g)≤u.M j+1) :
    b+(u.internal {g,j}).card ≤ u.M g+u.M j := by
  have from_g (z : u.Link) (hz : z∈u.internal {g,j}) : z.1=g ∧ u.target z=j := by
    obtain ⟨_,s,t⟩ := mem_filter.mp hz
    simp only [mem_insert,mem_singleton] at s t
    have diff := u.no_loop z
    rcases s with r|r
    · exact ⟨r,t.resolve_left (fun e => diff (e.trans r.symm))⟩
    have r' := t.resolve_right (fun e => diff (e.trans r.symm))
    exact (no (by simpa [r,r'] using u.forward z)).elim
  by_cases e : next59 g=j
  · subst j
    have sub : u.internal {g,next59 g} ⊆ u.emit g false := by
      rintro ⟨l,x,t⟩ hz
      obtain ⟨r,d⟩ := from_g _ hz
      change l=g at r
      subst l
      cases t
      · exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
      change (if x.val<u.v g then A g else B g)=next59 g at d
      split at d
      · exact ((u.distinct g).2.2.1 d).elim
      exact ((u.distinct g).2.2.2.2.1 d).elim
    have le : (u.emit g false).card ≤ u.h g := card_image_le.trans (by simp)
    exact (Nat.add_le_add_left ((card_le_card sub).trans le) b).trans wide.le
  have sub : u.internal {g,j} ⊆ (u.sublinks g j).image (fun q => (⟨g,q,true⟩ : u.Link)) := by
    rintro ⟨l,x,t⟩ hz
    obtain ⟨r,d⟩ := from_g _ hz
    change l=g at r
    subst l
    cases t
    · exact (e d).elim
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  have p := u.proper g j h
  omega

theorem pair_direct (g j : Fin a) (single : ¬(arc g j ∧ arc j g))
    (part : ∀ l, 0<u.v l ∧ u.v l<u.h l)
    (wide : ∀ l, b+u.h l=u.M l+u.M (next59 l))
    (size : ∀ p q, u.M p≤u.M q+1) :
    b+(u.internal {g,j}).card ≤ u.M g+u.M j := by
  by_cases e : arc j g
  · rw [Finset.pair_comm,Nat.add_comm (u.M g)]
    exact u.directed j g (fun r => single ⟨r,e⟩) (part j) (wide j) (size _ _)
  exact u.directed g j e (part g) (wide g) (size _ _)

#print axioms no_reverse
#print axioms pair_direct
end
end RectangularH3.U2Jan.Relay.Plan
