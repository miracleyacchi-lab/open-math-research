import ThirdW2FiniteRight0113

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

/-- In the normalized G2 left source, the three tests sharing yβ use
three original left vectors, not one vector counted three times. The
fourth test pairs x_k with y_k, after this block has been appended. -/
def g2LiteralTriple0203 {R : Type*} [Zero R] (a : I → R) :
    Matrix (Fin 3) (Fin 3×I) R :=
  Matrix.of fun u x => if u=x.1 then a x.2 else 0

theorem g2_literal_triple_kernel0203 (M : Matrix I J K) (yβ : J → K)
    (V : Fin 3 → I → K) :
    g2LiteralTriple0203 (M *ᵥ yβ) *ᵥ (fun x => V x.1 x.2) = 0 ↔
      ∀ u, dotProduct (V u) (M *ᵥ yβ)=0 := by
  have hh (u : Fin 3) :
      (g2LiteralTriple0203 (M *ᵥ yβ) *ᵥ (fun x => V x.1 x.2)) u =
        dotProduct (V u) (M *ᵥ yβ) := by
    let a := M *ᵥ yβ
    change (∑ x : Fin 3 × I, (if u=x.1 then a x.2 else 0) * V x.1 x.2) = _
    rw [Fintype.sum_prod_type]
    have hsum (v : Fin 3) :
        (∑ i : I, (if u=v then a i else 0)*V v i) =
          if u=v then (∑ i : I, a i*V v i) else 0 := by
      by_cases hu : u=v <;> simp [hu]
    simp_rw [hsum]
    simp [dotProduct,mul_comm,a]
  constructor
  · intro h u
    rw [← hh,h]
    rfl
  · intro h
    funext u
    exact (hh u).trans (h u)

theorem g2_literal_triple_rank0203 (a : I → K) (i : I) (hi : a i≠0) :
    (g2LiteralTriple0203 a).rank = 3 := by
  let c : Fin 3 ↪ Fin 3 × I := ⟨fun u => (u,i),fun _ _ h => congrArg Prod.fst h⟩
  have hD : (g2LiteralTriple0203 a).submatrix id c = Matrix.diagonal (fun _ : Fin 3 => a i) := by
    ext u v
    change (if u=v then a i else 0) = diagonal (fun _ : Fin 3 => a i) u v
    simp [Matrix.diagonal_apply]
  have hDet : ((g2LiteralTriple0203 a).submatrix id c).det ≠ 0 := by
    rw [hD,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hi)
  have hRank := (g2LiteralTriple0203 a).rank_submatrix_le id c
  rw [Matrix.rank_of_det_ne_zero hDet] at hRank
  exact le_antisymm ((g2LiteralTriple0203 a).rank_le_card_height.trans_eq (Fintype.card_fin _))
    ((Fintype.card_fin _).symm.le.trans hRank)

/-- Append the three shared-right tests using one genuine nonzero
pivot of M·yβ, preserving every previously selected original variable.
Each leaf uses 3|I|−3 free coordinates. -/
theorem g2_actual_triple_original_charts0203
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d))
    (yβ : J → Localization.Away d) :
    ∃ C : (Fin 3 ↪ Fin 3 × I) → W2.KernelChart d (Fin 3 × I) (Fintype.card (Fin 3 × I)-3),
      ∀ (z : Fin m → K) (hz : eval z d≠0) (V : Fin 3 → I → K),
        let f := g7PathEval d z hz
        let a := M.map f *ᵥ (f ∘ yβ)
        a ≠ 0 → (∀ u, dotProduct (V u) a = 0) →
        ∃ c : Fin 3 ↪ Fin 3 × I,
          W2.ReadKernelChart d (C c) z hz (fun x => V x.1 x.2) := by
  classical
  let A := g2LiteralTriple0203 (M *ᵥ yβ)
  have h := W2.finite_charts_for_original_right (P:=Fin 3) d A
  rw [Fintype.card_fin] at h
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro z hz V
  dsimp only
  intro hA hK
  let f := g7PathEval d z hz
  have hM (i : I) : f ((M *ᵥ yβ) i) = (M.map f *ᵥ (f ∘ yβ)) i := by
    simp [Matrix.mulVec,dotProduct]
  have hEq : A.map f = g2LiteralTriple0203 (M.map f *ᵥ (f ∘ yβ)) := by
    ext u a
    change f (if u=a.1 then (M *ᵥ yβ) a.2 else 0) =
      if u=a.1 then (M.map f *ᵥ (f ∘ yβ)) a.2 else 0
    by_cases hh : u=a.1
    · simp only [if_pos hh]
      exact hM _
    · simp only [if_neg hh,map_zero]
  have hNZ : ∃ i, (M.map f *ᵥ (f ∘ yβ)) i ≠ 0 := by
    by_contra! h0
    exact hA (funext h0)
  obtain ⟨i,hi⟩ := hNZ
  exact hC z hz (fun x => V x.1 x.2)
    (by rw [hEq]; simpa only [Fintype.card_fin] using g2_literal_triple_rank0203 _ i hi)
    (by rw [hEq]; exact (g2_literal_triple_kernel0203 (M.map f) (f ∘ yβ) V).mpr hK)

#print axioms g2_literal_triple_kernel0203
#print axioms g2_literal_triple_rank0203
#print axioms g2_actual_triple_original_charts0203
end RectangularH3.ThirdG9
