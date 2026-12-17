import EarlyHallCycle52

namespace RectangularH3.EarlyTransport46
open Finset
variable {T I J : Type*}

noncomputable def leafGood [Fintype I] (P : I → J → Prop)
    (leaf : T ↪ J) (t : T) : Finset I := by
  classical
  exact univ \ forbidden P (leaf t)

noncomputable def leafOpp [Fintype T] (P : I → J → Prop)
    (leaf : T ↪ J) (i : I) : Finset T := by
  classical
  exact univ.filter (fun t => ¬ P i (leaf t))

theorem leafGood_mem [Fintype I] (P : I → J → Prop) (leaf : T ↪ J) (t : T) (i : I) :
    i∈leafGood P leaf t ↔ P i (leaf t) := by
  classical
  simp only [leafGood, mem_sdiff, mem_univ, true_and, mem_forbidden, Classical.not_not]

theorem leafGood_two [Fintype I] (P : I → J → Prop) (leaf : T ↪ J)
    (hi : 4≤Fintype.card I) (hb : ∀ j, (forbidden P j).card≤2) (t : T) :
    2≤(leafGood P leaf t).card := by
  classical
  have hs := card_sdiff_add_card_eq_card (subset_univ (forbidden P (leaf t)))
  change (leafGood P leaf t).card + (forbidden P (leaf t)).card = _ at hs
  rw [card_univ] at hs
  have h := hb (leaf t)
  omega

theorem leafOpp_two [Fintype T] [Fintype J] (own full : I ↪ J) (leaf : T ↪ J) (i : I) :
    (leafOpp (cyclicAllowed own full) leaf i).card≤2 := by
  classical
  let U := omitted (allowed:=cyclicAllowed own full) {i}
  have inc : (leafOpp (cyclicAllowed own full) leaf i).map leaf ⊆ U := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hj
    change t ∈ univ.filter (fun t => ¬ cyclicAllowed own full i (leaf t)) at ht
    have hn := (mem_filter.mp ht).2
    change leaf t ∈ omitted (allowed:=cyclicAllowed own full) {i}
    rw [mem_omitted_own_full]
    intro v hv
    rw [mem_singleton.mp hv]
    by_cases h : own i=leaf t
    · exact Or.inl h
    · exact Or.inr (Classical.not_not.mp (fun h' => hn ⟨h,h'⟩))
  have h := card_le_card inc
  rw [card_map] at h
  exact h.trans (omitted_one_card own full i)

end RectangularH3.EarlyTransport46
