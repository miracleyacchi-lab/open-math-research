import U2AnchorMatch
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate Compact Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
variable {a k : ℕ} (u : Relay.Plan a) (g i : Fin a)

def internal (T : Finset (Fin a)) : Finset u.Link :=
  univ.filter (fun h => h.1∈T ∧ u.target h∈T)

def rowSet (i : Fin a) := univ.image (u.house i)

theorem rowSize (T : Finset (Fin a)) :
    (T.biUnion u.rowSet).card = ∑ j∈T,u.M j := by
  have dis : (T : Set (Fin a)).PairwiseDisjoint u.rowSet := by
    intro j _ l _ ne
    apply disjoint_left.mpr
    intro x xj xl
    obtain ⟨r,_,z⟩ := mem_image.mp xj
    obtain ⟨t,_,y⟩ := mem_image.mp xl
    exact ne (congrArg u.blk (z.trans y.symm))
  rw [card_biUnion dis]
  exact sum_congr rfl (fun j _ => by rw [rowSet,card_image_of_injective _ (u.house j).injective];simp)

/-- Each subset test is on group indices, regardless of b or c. -/
def Cuts (k : ℕ) : Prop :=
  ∀ T : Finset (Fin a), g∉T →
    (u.internal (insert g T)).card + (if i∈T then k else 0) ≤ ∑ j∈T,u.M j

theorem cell_of_cuts (ng : i≠g) (h : u.Cuts g i k) : u.cell g i k := by
  apply u.matching
  intro s
  let T := (s.image (u.goal i)).erase g
  let E := u.internal (insert g T)
  let O := univ.filter fun h : u.Link => Sum.inl h ∈ s ∧ h.1 ∉ insert g T
  let B := (univ : Finset (Fin k)).filter fun l => (Sum.inr l : u.Jobs k)∈s
  let Z := s.biUnion (u.permits g i)
  have tg : g∉T := notMem_erase _ _
  have dest (j : u.Jobs k) (hj : j∈s) : u.goal i j ∈ insert g T := by
    by_cases e : u.goal i j=g
    · rw [e];exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_erase.mpr ⟨e,mem_image.mpr ⟨j,hj,rfl⟩⟩)
  have total : s.card ≤ E.card+O.card+B.card := by
    have sub : s ⊆ ((E∪O).image Sum.inl ∪ B.image Sum.inr) := by
      rintro (j|l) hj
      · refine mem_union_left _ (mem_image.mpr ⟨j,?_,rfl⟩)
        by_cases e : j.1∈insert g T
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,dest _ hj⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,e⟩)
      exact mem_union_right _ (mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (card_union_le E O)) card_image_le))
  have bc : B.card ≤ if i∈T then k else 0 := by
    split
    · exact (card_le_univ _).trans (by simp)
    next hn =>
      have emp : B=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        have hi : i∈insert g T := dest (.inr l) (mem_filter.mp hl).2
        exact hn ((mem_insert.mp hi).resolve_left ng)
      simp [emp]
  have block (x : u.Point) (hx : x∈T.biUnion u.rowSet) : u.blk x∈T := by
    obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hl
  have out (x : u.Point) (hx : x∈O.image u.orig) : u.blk x∉insert g T := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2.2
  have dis : Disjoint (T.biUnion u.rowSet) (O.image u.orig) :=
    disjoint_left.mpr fun x h1 h2 => out x h2 (mem_insert_of_mem (block x h1))
  have sub : T.biUnion u.rowSet ∪ O.image u.orig ⊆ Z := by
    intro x hx
    rcases mem_union.mp hx with ho|ho
    · obtain ⟨ne,hit⟩ := mem_erase.mp (block x ho)
      obtain ⟨j,hj,eq⟩ := mem_image.mp hit
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,ne,.inl eq.symm⟩⟩
    have ne : u.blk x≠g := fun e => out x ho (mem_insert.mpr (.inl e))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ho
    exact mem_biUnion.mpr ⟨.inl j,(mem_filter.mp hj).2.1,mem_filter.mpr
      ⟨mem_univ _,ne,.inr ⟨j,rfl,rfl⟩⟩⟩
  have cap := card_le_card sub
  rw [card_union_of_disjoint dis,u.rowSize,card_image_of_injective _ u.orig_inj] at cap
  have co : E.card+(if i∈T then k else 0) ≤ ∑ j∈T,u.M j := h T tg
  change s.card≤Z.card
  omega

#print axioms cell_of_cuts
end
end RectangularH3.U2Jan.Relay.Plan
