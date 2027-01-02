import U2Twins
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Interpolate Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 35000
variable {a b k d m : ℕ} (u : Relay.Plan a)

def coreLinks (T : Finset (Fin a)) :=
  (univ : Finset u.Major).filter fun h => h.val.1∈T ∧ u.target h.val∈T

theorem fewer (T : Finset (Fin a)) : (u.coreLinks T).card ≤ (u.internal T).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  exact Subtype.val_injective.injOn

theorem pair_main (g j : Fin a) (dir : u.mainDir g j)
    (part : 0<u.v g ∧ u.v g<u.h g)
    (wide : b+u.h g=u.M g+u.M (next59 g)) (size : u.M (next59 g)≤u.M j+1) :
    b+(u.coreLinks {g,j}).card≤u.M g+u.M j := by
  have from_g (h : u.Major) (ok : h∈u.coreLinks {g,j}) :
      h.val.1=g ∧ u.target h.val=j := by
    obtain ⟨_,s,t⟩ := mem_filter.mp ok
    simp only [mem_insert,mem_singleton] at s t
    have n := u.no_loop h.val
    rcases s with l|l
    · exact ⟨l,t.resolve_left (fun e=>n (e.trans l.symm))⟩
    have r := t.resolve_right (fun e=>n (e.trans l.symm))
    have v : u.mainDir h.val.1 (u.target h.val) := h.property
    rw [l,r] at v
    exact (u.reverse_unique dir v).elim
  by_cases e : next59 g=j
  · subst j
    have sub : (u.coreLinks {g,next59 g}).card ≤ (u.emit g false).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      rintro ⟨⟨i,l,t⟩,p⟩ hz
      obtain ⟨r,d⟩ := from_g _ hz
      change i=g at r
      subst i
      cases t
      · exact mem_image.mpr ⟨l,mem_univ _,rfl⟩
      change (if l.val<u.v g then A g else B g)=next59 g at d
      split at d
      · exact ((u.distinct g).2.2.1 d).elim
      exact ((u.distinct g).2.2.2.2.1 d).elim
    have le : (u.emit g false).card≤u.h g := card_image_le.trans (by simp)
    omega
  have sub : (u.coreLinks {g,j}).card≤
      ((u.sublinks g j).image (fun q => (⟨g,q,true⟩ : u.Link))).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    rintro ⟨⟨i,l,t⟩,p⟩ hz
    obtain ⟨r,d⟩ := from_g _ hz
    change i=g at r
    subst i
    cases t
    · exact (e d).elim
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,d⟩,rfl⟩
  have le := sub.trans card_image_le
  have p := u.proper g j part
  omega

def reducedCuts (g i : Fin a) (k : ℕ) : Prop :=
  ∀ T : Finset (Fin a), g∉T →
    (u.coreLinks (insert g T)).card + (if i∈T then k else 0) ≤ ∑ j∈T,u.M j

theorem all_cuts (g i : Fin a) (part : ∀ l, 0<u.v l ∧ u.v l<u.h l)
    (wide : ∀ l, b+u.h l=u.M l+u.M (next59 l))
    (size : ∀ p q, u.M p≤u.M q+1)
    (bd : u.M g≤b) (hd : ∀j,u.h j≤d) (hm : ∀j,m≤u.M j)
    (cap : 3*d+2≤m) (loss : b-u.M g+d≤m+2) :
    u.reducedCuts g i (b-u.M g) := by
  intro T off
  rcases T.eq_empty_or_nonempty with h|h
  · subst T
    have z := u.fewer {g}
    rw [u.one,card_empty] at z
    simp [Nat.eq_zero_of_le_zero z]
  by_cases s : T.card=1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp s
    have lp : b+(u.coreLinks {g,j}).card ≤ u.M g+u.M j := by
      by_cases dir : u.mainDir g j
      · exact u.pair_main g j dir (part g) (wide g) (size _ _)
      rw [Finset.pair_comm,Nat.add_comm (u.M g)]
      exact u.pair_main j g (u.reverse_dir (by simpa using off) dir) (part j) (wide j) (size _ _)
    rw [sum_singleton]
    split <;>omega
  exact (Nat.add_le_add_right (u.fewer (insert g T)) _).trans
    (u.large_set g i T off (by have := card_pos.mpr h;omega) hd hm cap loss)

#print axioms all_cuts
end
end RectangularH3.U2Jan.Relay.Plan
