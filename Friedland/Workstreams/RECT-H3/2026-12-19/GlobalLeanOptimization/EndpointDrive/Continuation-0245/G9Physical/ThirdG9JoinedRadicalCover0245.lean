import ThirdG9ActualRadicalCover0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J P Q : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
  {m : ℕ}

structure G9JoinedRadicalChart0245 (d : MvPolynomial (Fin m) K) (I J : Type*) (u v : ℕ) where
  D : MvPolynomial (Fin (m+u+v)) K
  G : Localization.Away d →+* Localization.Away D
  x : I → Localization.Away D
  y : J → Localization.Away D

/-- Two rank-stratified radical fibres in independent original coordinate
blocks over one retained base. The second chart is formed on the first
chart and both bases are transported by the same evaluation. -/
theorem g9_joined_actual_radical_charts0245 (d : MvPolynomial (Fin m) K)
    (A : Matrix P I (Localization.Away d)) (B : Matrix Q J (Localization.Away d)) (ρ σ : ℕ) :
    ∃ C : (((Fin ρ ↪ P) × (Fin ρ ↪ I)) × ((Fin σ ↪ Q) × (Fin σ ↪ J))) →
      G9JoinedRadicalChart0245 d I J (Fintype.card I-ρ) (Fintype.card J-σ),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K) (y : J → K),
        let f := g7PathEval d z hz
        (A.map f).rank = ρ → (B.map f).rank = σ →
        (A.map f).mulVec x = 0 → (B.map f).mulVec y = 0 →
        ∃ p, ∃ (w : Fin (m+(Fintype.card I-ρ)+(Fintype.card J-σ)) → K)
          (hw : eval w (C p).D ≠ 0),
          let g := g7PathEval (C p).D w hw
          (∀ v, g ((C p).G v) = f v) ∧ g ∘ (C p).x = x ∧ g ∘ (C p).y = y := by
  classical
  obtain ⟨L,hL⟩ := g9_actual_radical_charts0245 d A ρ
  have hR' (i : (Fin ρ ↪ P) × (Fin ρ ↪ I)) :=
    g9_actual_radical_charts0245 (L i).D (B.map (L i).G) σ
  choose R hR using hR'
  let C (q : ((Fin ρ ↪ P) × (Fin ρ ↪ I)) × ((Fin σ ↪ Q) × (Fin σ ↪ J))) :
      G9JoinedRadicalChart0245 d I J (Fintype.card I-ρ) (Fintype.card J-σ) :=
    ⟨(R q.1 q.2).D,(R q.1 q.2).G.comp (L q.1).G,
      (R q.1 q.2).G ∘ (L q.1).v,(R q.1 q.2).v⟩
  refine ⟨C,?_⟩
  intro z hz x y
  dsimp only
  intro hA hB hx hy
  obtain ⟨i,t,ht,hX,hOld⟩ := hL z hz x hA hx
  let g := g7PathEval (L i).D t ht
  let f := g7PathEval d z hz
  have heq : (B.map (L i).G).map g = B.map f := by
    ext i j
    exact hOld _
  obtain ⟨j,w,hw,hY,hTrans⟩ := hR i t ht y
    (by rw [heq]; exact hB) (by rw [heq]; exact hy)
  refine ⟨(i,j),w,hw,?_,?_,hY⟩
  · intro v
    exact (hTrans ((L i).G v)).trans (hOld v)
  · funext p
    exact (hTrans ((L i).v p)).trans (congrFun hX p)

/-- The two G2 radicals cost rank(M) in each of the xk,yβ blocks.
These are literal original left and right coordinates, not two copies
of an arbitrary fixed-rank matrix. -/
theorem g2_actual_both_radical_charts0245 (d : MvPolynomial (Fin m) K)
    (M : Matrix I J (Localization.Away d)) (ρ : ℕ) :
    ∃ C : (((Fin ρ ↪ J) × (Fin ρ ↪ I)) × ((Fin ρ ↪ I) × (Fin ρ ↪ J))) →
      G9JoinedRadicalChart0245 d I J (Fintype.card I-ρ) (Fintype.card J-ρ),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (xk : I → K) (yβ : J → K),
        let f := g7PathEval d z hz
        (M.map f).rank = ρ → (M.map f)ᵀ.mulVec xk = 0 → (M.map f).mulVec yβ = 0 →
        ∃ p, ∃ (w : Fin (m+(Fintype.card I-ρ)+(Fintype.card J-ρ)) → K)
          (hw : eval w (C p).D ≠ 0),
          let g := g7PathEval (C p).D w hw
          (∀ v, g ((C p).G v) = f v) ∧ g ∘ (C p).x = xk ∧ g ∘ (C p).y = yβ := by
  obtain ⟨C,hC⟩ := g9_joined_actual_radical_charts0245 d Mᵀ M ρ ρ
  refine ⟨C,?_⟩
  intro z hz xk yβ
  dsimp only
  intro hR hx hy
  let f := g7PathEval d z hz
  have hh : Mᵀ.map f = (M.map f)ᵀ := rfl
  exact hC z hz xk yβ (by rw [hh,Matrix.rank_transpose]; exact hR) hR
    (by rw [hh]; exact hx) hy

#print axioms g9_joined_actual_radical_charts0245
#print axioms g2_actual_both_radical_charts0245
end RectangularH3.ThirdG9
