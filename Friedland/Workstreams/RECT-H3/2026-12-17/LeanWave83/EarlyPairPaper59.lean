import EarlyPairDegree59
import EarlyHallCycle52

namespace RectangularH3.EarlyTransport46

private theorem omitted_single_iff {I J : Type*} [Fintype J]
    (own full : I ↪ J) (i : I) (j : J) :
    j∈omitted (allowed:=cyclicAllowed own full) {i} ↔ ¬ cyclicAllowed own full i j := by
  classical
  simp only [omitted, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_neighbours, Finset.mem_singleton, exists_eq_left]

theorem cyclic_pair_targets_split {n a : ℕ} (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) :
    ∃ f : Fin n ↪ Fin a, ∀ i,
      cyclicAllowed own (fullSuccessor own) i (f i) ∧
      cyclicAllowed own (fullSuccessor own) (finRotate n i) (f i) := by
  classical
  let full := fullSuccessor own
  let R : Fin n → Finset (Fin a) := fun i => omitted (allowed:=cyclicAllowed own full) {i}
  let B : Fin a → Finset (Fin n) := forbidden (cyclicAllowed own full)
  have size : Fintype.card (Fin n) ≤ Fintype.card (Fin a) := by
    simpa only [Fintype.card_fin] using hna
  have wide : 8 ≤ Fintype.card (Fin a) := by simpa only [Fintype.card_fin] using ha
  have row : ∀ i, (R i).card≤2 := omitted_one_card own full
  have col : ∀ j, (B j).card≤2 := two_exclusions own full
  have transpose : ∀ i j, j∈R i → i∈B j := by
    intro i j h
    exact mem_forbidden.mpr ((omitted_single_iff own full i j).mp h)
  obtain ⟨f,hf⟩ := pair_match_of_exclusions R B (finRotate n) size wide row col transpose
  refine ⟨f, fun i => ⟨?_,?_⟩⟩
  · exact Classical.not_not.mp (fun h => (hf i).1 ((omitted_single_iff own full i _).mpr h))
  · exact Classical.not_not.mp (fun h => (hf i).2 ((omitted_single_iff own full _ _).mpr h))

#print axioms cyclic_pair_targets_split
end RectangularH3.EarlyTransport46
