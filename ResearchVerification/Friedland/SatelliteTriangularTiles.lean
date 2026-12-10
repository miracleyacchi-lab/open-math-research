import ResearchVerification.Friedland.SatellitePrefixRank

/-! Finite block triangular independence for the actual ordered
quotient sectors of uniform-satellite-overmark/PROOF.md. Earlier
probes may contribute to later sectors (in particular the final
anchor diagonal); later probes must vanish in earlier sectors. -/

namespace ResearchVerification.Friedland.SatelliteTriangularTiles

open scoped BigOperators

variable {B : Type} [Fintype B] [LinearOrder B]
    {I U : B → Type} [∀ b,Fintype (I b)] [∀ b,Fintype (U b)]

def diagonalTile (M : Matrix (Σ b,I b) (Σ b,U b) ℂ) (b : B) :
    Matrix (I b) (U b) ℂ :=
  M.submatrix (fun i => ⟨b,i⟩) (fun j => ⟨b,j⟩)

omit [∀ b,Fintype (I b)] in
/-- Every actual selected column is independent if the projected
columns are independent on their own sector and the cross-sector
matrix has the stated triangular zero entries. -/
theorem columns_independent (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (hz : ∀ (b d : B),b < d → ∀ (i : I b) (j : U d),
      M ⟨b,i⟩ ⟨d,j⟩=0)
    (hi : ∀ b,LinearIndependent ℂ (diagonalTile M b).col) :
    LinearIndependent ℂ M.col := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf u
  by_contra hu
  let S : Finset B := Finset.univ.filter (fun b => ∃ j : U b,f ⟨b,j⟩ ≠ 0)
  have hS : S.Nonempty :=
    ⟨u.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u.2,hu⟩⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S id hS
  have hbefore (d : B) (hd : d < b) (j : U d) : f ⟨d,j⟩=0 := by
    by_contra hn
    have H : d∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,hn⟩⟩
    exact (not_le_of_gt hd) (hmin d H)
  have hrow (i : I b) :
      (∑ j : U b,f ⟨b,j⟩*M ⟨b,i⟩ ⟨b,j⟩)=0 := by
    have H : (∑ d,∑ j : U d,f ⟨d,j⟩*M ⟨b,i⟩ ⟨d,j⟩)=0 := by
      have H' := congrFun hf (⟨b,i⟩ : Σ d,I d)
      simpa [Matrix.col,Fintype.sum_sigma] using H'
    rw [Finset.sum_eq_single b] at H
    · exact H
    · intro d _ hd
      apply Finset.sum_eq_zero
      intro j _
      rcases lt_or_gt_of_ne hd with h|h
      · rw [hbefore d h j,zero_mul]
      · rw [hz b d h i j,mul_zero]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  have hlocal : (∑ j : U b,f ⟨b,j⟩ • (diagonalTile M b).col j)=0 := by
    funext i
    simpa [diagonalTile,Matrix.col] using hrow i
  have hzero := Fintype.linearIndependent_iff.mp (hi b)
    (fun j : U b => f ⟨b,j⟩) hlocal
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hb).2
  exact hj (hzero j)

/-- No independence assumption between off-diagonal entries is made.
This is the precise rank conclusion needed after the local finite
tiles have been specialized on their common factor space. -/
theorem rank_eq (M : Matrix (Σ b,I b) (Σ b,U b) ℂ)
    (hz : ∀ (b d : B),b < d → ∀ (i : I b) (j : U d),
      M ⟨b,i⟩ ⟨d,j⟩=0)
    (hi : ∀ b,LinearIndependent ℂ (diagonalTile M b).col) :
    M.rank=∑ b,Fintype.card (U b) := by
  rw [SatellitePrefixRank.rank_of_injective M
    (Matrix.mulVec_injective_iff.mpr (columns_independent M hz hi)),
    Fintype.card_sigma]

#print axioms columns_independent
#print axioms rank_eq

end ResearchVerification.Friedland.SatelliteTriangularTiles
