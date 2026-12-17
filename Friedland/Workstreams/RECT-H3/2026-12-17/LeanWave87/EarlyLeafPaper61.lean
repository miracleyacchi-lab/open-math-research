import EarlyLeafProduct61
import EarlyLeafIncidence61

namespace RectangularH3.EarlyTransport46

theorem leaf_paper_match {T : Type*} [Fintype T] {n a cap : ℕ}
    (hn : 4≤n) (hc : 0<cap) (size : Fintype.card T≤n*cap)
    (own : Fin n ↪ Fin a) (leaf : T ↪ Fin a) :
    ∃ f : T ↪ Fin n × Fin cap, ∀ t,
      cyclicAllowed own (fullSuccessor own) (f t).1 (leaf t) := by
  classical
  let full := fullSuccessor own
  let P := cyclicAllowed own full
  let A := leafGood P leaf
  let B := leafOpp P leaf
  have hr : ∀ t, 2≤(A t).card :=
    leafGood_two P leaf (by simpa only [Fintype.card_fin] using hn) (two_exclusions own full)
  have hb : ∀ i, (B i).card≤2 := leafOpp_two own full leaf
  have hop : ∀ t i, i∉A t → t∈B i := by
    intro t i h
    change t ∈ Finset.univ.filter (fun t => ¬ P i (leaf t))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
      h ((leafGood_mem P leaf t i).mpr he)⟩
  have hs : Fintype.card T ≤ Fintype.card (Fin n)*cap := by
    simpa only [Fintype.card_fin] using size
  obtain ⟨f,hf⟩ := match_leaf_product A B hc hs hr hb hop
  exact ⟨f,fun t => (leafGood_mem P leaf t _).mp (hf t)⟩

#print axioms leaf_paper_match
end RectangularH3.EarlyTransport46
