import PacketBinOpen

/-!
# G49A §1.2: exact row rank, not only column injectivity at full budget

The matrix is the actual polynomial bin matrix with k columns of length
e. If n*m < k*e, the proof restricts only its *columns* to the occupied
prefix. Rows on the split column are not silently discarded.
-/
namespace RectangularH3.Packet.Bin
open Matrix Module

theorem rank_exact (k n : ℕ) {m e : ℕ} (he : 0<e) (hle : e≤m) :
    ∃ t z : Fin m → ℂ, Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      finrank ℂ (LinearMap.range (evalMatrix (k*e) e n t z).mulVecLin) = min (n*m) (k*e) := by
  let N := min (n*m) (k*e)
  have he' : N ≤ k*e := min_le_right _ _
  have hn : N ≤ n*m := min_le_left _ _
  obtain ⟨t,z,ht,hz,hi⟩ := distinct_rank (he.trans_le hle) he hle hn
  refine ⟨t,z,ht,hz,le_antisymm (le_min ?_ ?_) ?_⟩
  · simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] using
      (LinearMap.range (evalMatrix (k*e) e n t z).mulVecLin).finrank_le
  · simpa only [Module.finrank_pi,Fintype.card_fin] using
      (evalMatrix (k*e) e n t z).mulVecLin.finrank_range_le
  have hx : finrank ℂ (LinearMap.range (evalMatrix N e n t z).mulVecLin) = N := by
    change Function.Injective (evalMatrix N e n t z).mulVecLin at hi
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin]
  refine hx.ge.trans (Submodule.finrank_mono ?_)
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE he' i,rfl⟩

#print axioms rank_exact
end RectangularH3.Packet.Bin
