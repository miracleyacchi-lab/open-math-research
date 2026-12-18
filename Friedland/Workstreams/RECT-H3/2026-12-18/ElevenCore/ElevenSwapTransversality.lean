import ElevenRootTransversality

namespace RectangularH3.ElevenCore

theorem swapped_partition_complement
    (i : {i // i ∈ leftNodes}) (j : {j // j ∈ rightNodes}) :
    (insert j.val (leftNodes.erase i.val))ᶜ =
      insert i.val (rightNodes.erase j.val) := by
  classical
  have hc : leftNodesᶜ = rightNodes := by decide
  have hi := i.property
  have hj := j.property
  have hj' : j.val ∉ leftNodes :=
    fun h => Finset.disjoint_left.mp node_partition.1 h hj
  have hi' : i.val ∉ rightNodes :=
    fun h => Finset.disjoint_left.mp node_partition.1 hi h
  ext l
  have hl : l ∈ rightNodes ↔ l ∉ leftNodes := by
    rw [← hc, Finset.mem_compl]
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
  by_cases hli : l = i.val
  · subst l
    have hij : i.val ≠ j.val := fun h => hj' (h ▸ hi)
    simp [hij]
  · by_cases hlj : l = j.val
    · subst l
      simp [hli]
    · simp [hli, hlj, hl]

theorem swapped_scalar_transverse
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (i : {i // i ∈ leftNodes}) (j : {j // j ∈ rightNodes}) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z
        (scalarProduct d.1 (fun k => (swapRight z rightNodes i.val j.val).coeff k.val) +
         scalarProduct (fun k => (swapLeft z leftNodes i.val j.val).coeff k.val) d.2)) := by
  classical
  have hj : j.val ∉ leftNodes :=
    fun h => Finset.disjoint_left.mp node_partition.1 h j.property
  have hc : (insert j.val (leftNodes.erase i.val)).card = 8 := by
    rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem i.property, node_partition.2.2.1]
  simpa only [swapLeft, swapRight, swapped_partition_complement i j] using
    root_partition_transverse z hz (insert j.val (leftNodes.erase i.val)) hc

#print axioms swapped_scalar_transverse
end RectangularH3.ElevenCore
