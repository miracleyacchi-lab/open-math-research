import ElevenLiteralRowsProof
import ElevenIndexedBridge

namespace RectangularH3.ElevenCore

/-- Reindexing all columns by an equivalence and selecting arbitrary rows
preserves the homogeneous matrix equations. -/
theorem selected_reindexed_zero
    {ι κ σ : Type*} [Fintype ι] [Fintype σ]
    {K : Type*} [Field K]
    (A : Matrix κ ι K) (e : σ ≃ ι) (pick : σ → κ)
    (z : ι → K) (hz : A.mulVec z = 0) :
    (fun i j => A (pick i) (e j) : Matrix σ σ K).mulVec
      (fun j => z (e j)) = 0 := by
  funext i
  change (∑ j : σ, A (pick i) (e j) * z (e j)) = 0
  calc
    _ = ∑ j : ι, A (pick i) j * z j :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = 0 := congrFun hz (pick i)

/-- A selected minor with a checked inverse proves the original ordered
kernel trivial once its entries are identified with the literal matrix. -/
theorem ordered_full_rank_of_reindexed_minor
    (n h m k N : ℕ) (diag : Bool) (selected : List ℕ)
    (C : Matrix (Fin N) (Fin N) F)
    (hC : C * concreteMinor n h m k N diag selected = 1)
    (e : Fin N ≃ Unknown n h m)
    (pick : Fin N → Row n h m k)
    (hm : concreteMinor n h m k N diag selected =
      (fun i j => literalMatrix n h m k diag (pick i) (e j))) :
    OrderedFullRank n h m k diag := by
  apply ordered_full_rank_of_indexed_minor n h m k N diag selected C hC e e.surjective
  intro Z hZ
  rw [hm]
  exact selected_reindexed_zero _ e pick _ (literal_rows_zero n h m k diag Z hZ)

#print axioms selected_reindexed_zero
#print axioms ordered_full_rank_of_reindexed_minor

end RectangularH3.ElevenCore
