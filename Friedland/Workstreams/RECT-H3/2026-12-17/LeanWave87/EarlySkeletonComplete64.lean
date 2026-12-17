import EarlyPairPaper59
import EarlyLeafPaper61
import EarlyReceiverModulo55

namespace RectangularH3.EarlyTransport46

def leafCap (n a : ℕ) : ℕ := max 1 ((a-n+n-1)/n)

theorem physical_skeleton {n a : ℕ} (hn : 4≤n) (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) :
    ∃ paired : Fin n ↪ Fin a,
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i) ∧
        cyclicAllowed own (fullSuccessor own) (finRotate n i) (paired i)) ∧
      ∃ leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a),
        ∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val := by
  classical
  obtain ⟨paired, hp⟩ := cyclic_pair_targets_split ha hna own
  let T := {g : Fin a // g∉Set.range paired}
  have hT : Fintype.card T = a-n := by
    change Fintype.card {g : Fin a // g∉Set.range paired} = a-n
    rw [Fintype.card_subtype_compl, Fintype.card_range paired]
    simp only [Fintype.card_fin]
  have hcap : 0<leafCap n a := by
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcov := ceilSlot_cover (a-n) (show 0<n by omega)
  have hsize : Fintype.card T≤n*leafCap n a := by
    rw [hT]
    exact hcov.trans (by
      rw [Nat.mul_comm ((a-n+n-1)/n) n]
      exact Nat.mul_le_mul_left n (le_max_right _ _))
  obtain ⟨f,hf⟩ := leaf_paper_match hn hcap hsize own
    (Function.Embedding.subtype (fun g : Fin a => g∉Set.range paired))
  exact ⟨paired,hp,f,hf⟩

#print axioms physical_skeleton
end RectangularH3.EarlyTransport46
