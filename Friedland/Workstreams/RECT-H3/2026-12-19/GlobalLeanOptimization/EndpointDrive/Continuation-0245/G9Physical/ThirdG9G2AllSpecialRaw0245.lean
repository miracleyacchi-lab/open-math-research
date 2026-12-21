import ThirdG9SpecialOneRadicalRaw0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

abbrev G2NonradicalCode0245 (I J : Type*) := (Fin 3 ↪ Fin 3 × I) × (Fin 1 ↪ J)
abbrev G2LeftRadicalCode0245 (I J : Type*) (ρ : ℕ) :=
  ((Fin 2 ↪ Fin 2) × (Fin 2 ↪ Fin 2 × I)) × ((Fin ρ ↪ J) × (Fin ρ ↪ I))
abbrev G2RightRadicalCode0245 (I J : Type*) (ρ : ℕ) :=
  ((Fin ρ ↪ I) × (Fin ρ ↪ J)) × ((Fin 1 ↪ Fin 1) × (Fin 1 ↪ J))
abbrev G2BothRadicalCode0245 (I J : Type*) (ρ : ℕ) :=
  ((Fin ρ ↪ J) × (Fin ρ ↪ I)) × ((Fin ρ ↪ I) × (Fin ρ ↪ J))
abbrev G2SpecialCode0245 (I J : Type*) (ρ : ℕ) :=
  G2NonradicalCode0245 I J ⊕ (G2LeftRadicalCode0245 I J ρ ⊕
    (G2RightRadicalCode0245 I J ρ ⊕ G2BothRadicalCode0245 I J ρ))

/-- All four rank/radical branches, on one rational old base. New
parameters are only coordinates of the special original labels. The
missing dimension is actual chart length, not a free postulate of
transversality for intersecting coordinate blocks. -/
theorem g2_special_all_raw_charts0245 (d : MvPolynomial (Fin m) K)
    (M : Matrix I J (Localization.Away d)) (ρ : ℕ)
    (hr : 2≤ρ) (hI : ρ≤Fintype.card I) (hJ : ρ≤Fintype.card J) :
    ∃ C : G2SpecialCode0245 I J ρ → G2SpecialRawChart0245 d I J,
      (∀ q, (C q).n + min 4 (ρ+1) ≤ m+3*Fintype.card I+2*Fintype.card J) ∧
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K),
        let f := g7PathEval d z hz
        let a := (M.map f).mulVec (Y 0)
        let b := (M.map f).vecMul (V 2)
        (M.map f).rank = ρ → (∀ u, dotProduct (V u) a=0) →
        dotProduct b (Y 1)=0 → ∃ q, G2SpecialRawRead0245 d (C q) z hz V Y := by
  classical
  obtain ⟨N,hN,hNread⟩ := g2_special_nonradical_raw_charts0245 d M
  obtain ⟨L,hL,hLread⟩ := g2_special_left_radical_raw_charts0245 d M ρ
  obtain ⟨R,hR,hRread⟩ := g2_special_right_radical_raw_charts0245 d M ρ
  obtain ⟨B,hB,hBread⟩ := g2_special_both_radical_raw_charts0245 d M ρ
  let C : G2SpecialCode0245 I J ρ → G2SpecialRawChart0245 d I J :=
    Sum.elim N (Sum.elim L (Sum.elim R B))
  refine ⟨C,?_,?_⟩
  · intro q
    rcases q with q|q|q|q
    · change (N q).n + min 4 (ρ+1) ≤ _
      rw [hN]
      simp only [G2LeftSlots0245,G2RightSlots0245,Fintype.card_prod,Fintype.card_fin]
      omega
    · change (L q).n + min 4 (ρ+1) ≤ _
      rw [hL]
      simp only [Fintype.card_prod,Fintype.card_fin]
      omega
    · change (R q).n + min 4 (ρ+1) ≤ _
      rw [hR]
      simp only [Fintype.card_prod,Fintype.card_fin]
      omega
    · change (B q).n + min 4 (ρ+1) ≤ _
      rw [hB]
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega
  · intro z hz V Y
    dsimp only
    intro hRank hT h4
    let f := g7PathEval d z hz
    by_cases ha : (M.map f).mulVec (Y 0)=0 <;> by_cases hb : (M.map f).vecMul (V 2)=0
    · obtain ⟨q,hq⟩ := hBread z hz V Y hRank
        (by rw [Matrix.mulVec_transpose]; exact hb) ha
      exact ⟨.inr (.inr (.inr q)),hq⟩
    · obtain ⟨q,hq⟩ := hRread z hz V Y hRank ha hb h4
      exact ⟨.inr (.inr (.inl q)),hq⟩
    · obtain ⟨q,hq⟩ := hLread z hz V Y hRank
        (by rw [Matrix.mulVec_transpose]; exact hb) ha (fun u => hT u.castSucc)
      exact ⟨.inr (.inl q),hq⟩
    · obtain ⟨q,hq⟩ := hNread z hz V Y ha hb hT h4
      exact ⟨.inl q,hq⟩

#print axioms g2_special_all_raw_charts0245
end RectangularH3.ThirdG9
