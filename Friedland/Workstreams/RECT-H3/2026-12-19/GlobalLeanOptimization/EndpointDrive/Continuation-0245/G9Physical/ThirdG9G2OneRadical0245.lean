import ThirdG9JoinedRadicalCover0245
import ThirdG9ActualG2Fourth0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

/-- Right-radical yβ, with the genuine nonradical original xk
already retained in the raw variables. Only the yk fourth row remains
after the rank-ρ radical; it is appended on this same base. -/
theorem g2_actual_right_radical_charts0245 (d : MvPolynomial (Fin m) K)
    (M : Matrix I J (Localization.Away d)) (xk : I → Localization.Away d) (ρ : ℕ) :
    ∃ C : (((Fin ρ ↪ I) × (Fin ρ ↪ J)) × ((Fin 1 ↪ Fin 1) × (Fin 1 ↪ J))) →
      G9JoinedRadicalChart0245 d J J (Fintype.card J-ρ) (Fintype.card J-1),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (yβ yk : J → K),
        let f := g7PathEval d z hz
        let b := (M.map f).vecMul (f ∘ xk)
        (M.map f).rank = ρ → (M.map f).mulVec yβ = 0 → b ≠ 0 → dotProduct b yk = 0 →
        ∃ p, ∃ (w : Fin (m+(Fintype.card J-ρ)+(Fintype.card J-1)) → K)
          (hw : eval w (C p).D ≠ 0),
          let g := g7PathEval (C p).D w hw
          (∀ v, g ((C p).G v) = f v) ∧ g ∘ (C p).x = yβ ∧ g ∘ (C p).y = yk := by
  classical
  obtain ⟨C,hC⟩ := g9_joined_actual_radical_charts0245 d M (g2LiteralFourth0245 M xk) ρ 1
  refine ⟨C,?_⟩
  intro z hz yβ yk
  dsimp only
  intro hR hY hB h4
  let f := g7PathEval d z hz
  have hMap : (g2LiteralFourth0245 M xk).map f = g2LiteralFourth0245 (M.map f) (f ∘ xk) :=
    g2_fourth_map0245 f.toRingHom M xk
  have hex : ∃ j, ((M.map f).vecMul (f ∘ xk)) j ≠ 0 := by
    by_contra! h0
    exact hB (funext h0)
  obtain ⟨j,hj⟩ := hex
  exact hC z hz yβ yk hR
    (by rw [hMap]; exact g2_fourth_rank0245 _ _ j hj) hY
    (by rw [hMap]; exact (g2_fourth_kernel0245 _ _ _).mpr h4)

def g2LiteralPair0245 {R : Type*} [Zero R] (a : I → R) :
    Matrix (Fin 2) (Fin 2 × I) R :=
  fun u p => if u=p.1 then a p.2 else 0

theorem g2_literal_pair_rank0245 (a : I → K) (i : I) (hi : a i≠0) :
    (g2LiteralPair0245 a).rank = 2 := by
  let c : Fin 2 ↪ Fin 2 × I := ⟨fun u => (u,i),fun _ _ h => congrArg Prod.fst h⟩
  have hD : (g2LiteralPair0245 a).submatrix id c = Matrix.diagonal (fun _ : Fin 2 => a i) := by
    ext u v
    change (if u=v then a i else 0) = diagonal (fun _ : Fin 2 => a i) u v
    simp [Matrix.diagonal_apply]
  have hDet : ((g2LiteralPair0245 a).submatrix id c).det ≠ 0 := by
    rw [hD,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hi)
  have hRank := (g2LiteralPair0245 a).rank_submatrix_le id c
  rw [Matrix.rank_of_det_ne_zero hDet] at hRank
  exact le_antisymm ((g2LiteralPair0245 a).rank_le_card_height.trans_eq (Fintype.card_fin _))
    ((Fintype.card_fin _).symm.le.trans hRank)

theorem g2_literal_pair_kernel0245 (a : I → K) (V : Fin 2 → I → K)
    (h : ∀ u, dotProduct (V u) a=0) :
    (g2LiteralPair0245 a).mulVec (fun p => V p.1 p.2) = 0 := by
  funext u
  change (∑ p : Fin 2 × I, (if u=p.1 then a p.2 else 0)*V p.1 p.2) = 0
  rw [Fintype.sum_prod_type]
  have hsum (v : Fin 2) :
      (∑ i : I, (if u=v then a i else 0)*V v i) = if u=v then (∑ i : I, a i*V v i) else 0 := by
    by_cases hu : u=v <;> simp [hu]
  simp_rw [hsum]
  simpa [dotProduct,mul_comm] using h u

/-- Left-radical xk: exactly the two surviving shared-yβ rows, and
the full rank-ρ radical cover for xk. yk stays unrestricted. -/
theorem g2_actual_left_radical_charts0245 (d : MvPolynomial (Fin m) K)
    (M : Matrix I J (Localization.Away d)) (yβ : J → Localization.Away d) (ρ : ℕ) :
    ∃ C : (((Fin 2 ↪ Fin 2) × (Fin 2 ↪ Fin 2 × I)) × ((Fin ρ ↪ J) × (Fin ρ ↪ I))) →
      G9JoinedRadicalChart0245 d (Fin 2 × I) I (Fintype.card (Fin 2 × I)-2) (Fintype.card I-ρ),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 2 → I → K) (xk : I → K),
        let f := g7PathEval d z hz
        let a := (M.map f).mulVec (f ∘ yβ)
        (M.map f).rank = ρ → (M.map f)ᵀ.mulVec xk = 0 → a ≠ 0 →
        (∀ u, dotProduct (V u) a = 0) →
        ∃ p, ∃ (w : Fin (m+(Fintype.card (Fin 2 × I)-2)+(Fintype.card I-ρ)) → K)
          (hw : eval w (C p).D ≠ 0),
          let g := g7PathEval (C p).D w hw
          (∀ v, g ((C p).G v) = f v) ∧ g ∘ (C p).x = (fun p => V p.1 p.2) ∧ g ∘ (C p).y = xk := by
  classical
  let A := g2LiteralPair0245 (M.mulVec yβ)
  obtain ⟨C,hC⟩ := g9_joined_actual_radical_charts0245 d A Mᵀ 2 ρ
  refine ⟨C,?_⟩
  intro z hz V xk
  dsimp only
  intro hR hX hA hK
  let f := g7PathEval d z hz
  have hA' : A.map f = g2LiteralPair0245 ((M.map f).mulVec (f ∘ yβ)) := by
    ext u a
    change f (if u=a.1 then (M *ᵥ yβ) a.2 else 0) =
      if u=a.1 then (M.map f *ᵥ (f ∘ yβ)) a.2 else 0
    by_cases hh : u=a.1
    · simp only [if_pos hh]
      exact RingHom.map_mulVec f.toRingHom M yβ a.2
    · simp only [if_neg hh,map_zero]
  have hMt : Mᵀ.map f = (M.map f)ᵀ := rfl
  have hNZ : ∃ j, ((M.map f).mulVec (f ∘ yβ)) j ≠ 0 := by
    by_contra! h
    exact hA (funext h)
  obtain ⟨j,hj⟩ := hNZ
  exact hC z hz _ xk (by rw [hA']; exact g2_literal_pair_rank0245 _ j hj)
    (by rw [hMt,Matrix.rank_transpose]; exact hR)
    (by rw [hA']; exact g2_literal_pair_kernel0245 _ V hK)
    (by rw [hMt]; exact hX)

/-- Exact slot accounting for the four genuine branches. Counts include
the original free labels not removed by the relevant chart. -/
theorem g2_special_slot_losses0245 (A B ρ : ℕ) (hr : 2≤ρ) (hA : ρ≤A) (hB : ρ≤B) :
    B+(3*A-3)+(B-1)+4 = 3*A+2*B ∧
    2*B+(2*A-2)+(A-ρ)+(ρ+2) = 3*A+2*B ∧
    3*A+(B-ρ)+(B-1)+(ρ+1) = 3*A+2*B ∧
    2*A+B+(A-ρ)+(B-ρ)+2*ρ = 3*A+2*B ∧
    min 4 (ρ+1) ≤ 4 ∧ min 4 (ρ+1) ≤ ρ+2 ∧
    min 4 (ρ+1) ≤ ρ+1 ∧ min 4 (ρ+1) ≤ 2*ρ := by
  omega

#print axioms g2_actual_left_radical_charts0245
#print axioms g2_actual_right_radical_charts0245
#print axioms g2_special_slot_losses0245
end RectangularH3.ThirdG9
