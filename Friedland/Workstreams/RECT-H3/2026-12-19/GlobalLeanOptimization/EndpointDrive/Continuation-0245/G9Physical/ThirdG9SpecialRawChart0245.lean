import ThirdG9G2FreeOriginalSlots0245
import ThirdG9ActualG2FourJoin0245
import ThirdG9JoinedRadicalCover0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

structure G2SpecialRawChart0245 (d : MvPolynomial (Fin m) K) (I J : Type*) where
  n : ℕ
  D : MvPolynomial (Fin n) K
  G : Localization.Away d →+* Localization.Away D
  X : Fin 3 → I → Localization.Away D
  Y : Fin 2 → J → Localization.Away D

def G2SpecialRawRead0245 (d : MvPolynomial (Fin m) K) (C : G2SpecialRawChart0245 d I J)
    (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K) : Prop :=
  ∃ w : Fin C.n → K, ∃ hw : eval w C.D ≠ 0,
    let g := g7PathEval C.D w hw
    (∀ u, g (C.G u) = g7PathEval d z hz u) ∧
      (∀ j, g ∘ C.X j = V j) ∧ (∀ j, g ∘ C.Y j = Y j)

/-- The nonradical chart includes yβ as a new disjoint original block.
It consumes the old ordinary raw chart without changing any of its
labels or projective form coordinates. -/
theorem g2_special_nonradical_raw_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d)) :
    ∃ C : ((Fin 3 ↪ Fin 3 × I) × (Fin 1 ↪ J)) → G2SpecialRawChart0245 d I J,
      (∀ q, (C q).n = m + Fintype.card J + G2LeftSlots0245 I + G2RightSlots0245 J) ∧
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K),
        let f := g7PathEval d z hz
        let a := (M.map f).mulVec (Y 0)
        let b := (M.map f).vecMul (V 2)
        a ≠ 0 → b ≠ 0 → (∀ u, dotProduct (V u) a=0) → dotProduct b (Y 1)=0 →
        ∃ q, G2SpecialRawRead0245 d (C q) z hz V Y := by
  classical
  let e := Fintype.equivFin J
  let L := g2FreeOriginalSlots0245 d e
  obtain ⟨R,hR⟩ := g2_actual_four_original_charts0245 L.D (M.map L.G) L.v
  let C (q : (Fin 3 ↪ Fin 3 × I) × (Fin 1 ↪ J)) : G2SpecialRawChart0245 d I J :=
    ⟨_,(R q).D,(R q).G.comp L.G,fun j i => (R q).left (j,i),
      Fin.cases ((R q).G ∘ L.v) (fun _ => (R q).right)⟩
  refine ⟨C,fun _ => rfl,?_⟩
  intro z hz V Y
  dsimp only
  intro ha hb hT h4
  obtain ⟨t,ht,hβ,hOld⟩ := g2_free_original_slots_read0245 d e z hz (Y 0)
  let g := g7PathEval L.D t ht
  let f := g7PathEval d z hz
  have hM : (M.map L.G).map g = M.map f := by ext i j; exact hOld _
  obtain ⟨q,u,hu,hNext,hV,hK⟩ := hR t ht V (Y 1)
    (by rw [hM,hβ]; exact ha) (by rw [hM]; exact hb)
    (by rw [hM,hβ]; exact hT) (by rw [hM]; exact h4)
  refine ⟨q,u,hu,?_,?_,?_⟩
  · intro φ
    exact (hNext (L.G φ)).trans (hOld φ)
  · intro j
    funext i
    exact congrFun hV (j,i)
  · intro j
    cases j using Fin.cases with
    | zero =>
      funext i
      exact (hNext (L.v i)).trans (congrFun hβ i)
    | succ l =>
      have hh : l = 0 := Subsingleton.elim _ _
      subst l
      exact hK

/-- Both-radical cover retaining exactly the additional free xβ,v,yk
labels, and solving xk,yβ on a single projective-rank matrix. -/
theorem g2_special_both_radical_raw_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d)) (ρ : ℕ) :
    ∃ C : (((Fin ρ ↪ J) × (Fin ρ ↪ I)) × ((Fin ρ ↪ I) × (Fin ρ ↪ J))) →
      G2SpecialRawChart0245 d I J,
      (∀ q, (C q).n = m+Fintype.card ((Fin 2 × I) ⊕ J)+(Fintype.card I-ρ)+(Fintype.card J-ρ)) ∧
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K),
        let f := g7PathEval d z hz
        (M.map f).rank = ρ →
        (M.map f)ᵀ.mulVec (V 2)=0 → (M.map f).mulVec (Y 0)=0 →
        ∃ q, G2SpecialRawRead0245 d (C q) z hz V Y := by
  classical
  let e := Fintype.equivFin ((Fin 2 × I) ⊕ J)
  let L := g2FreeOriginalSlots0245 d e
  obtain ⟨R,hR⟩ := g2_actual_both_radical_charts0245 L.D (M.map L.G) ρ
  let C (q : ((Fin ρ ↪ J) × (Fin ρ ↪ I)) × ((Fin ρ ↪ I) × (Fin ρ ↪ J))) :
      G2SpecialRawChart0245 d I J :=
    ⟨_,(R q).D,(R q).G.comp L.G,
      Fin.lastCases (R q).x (fun j i => (R q).G (L.v (.inl (j,i)))),
      Fin.cases (R q).y (fun _ j => (R q).G (L.v (.inr j)))⟩
  refine ⟨C,fun _ => rfl,?_⟩
  intro z hz V Y
  dsimp only
  intro hRank hX hY
  let free : (Fin 2 × I) ⊕ J → K :=
    Sum.elim (fun p => V p.1.castSucc p.2) (Y 1)
  obtain ⟨t,ht,hFree,hOld⟩ := g2_free_original_slots_read0245 d e z hz free
  let g := g7PathEval L.D t ht
  let f := g7PathEval d z hz
  have hM : (M.map L.G).map g = M.map f := by ext i j; exact hOld _
  obtain ⟨q,u,hu,hNext,hK,hB⟩ := hR t ht (V 2) (Y 0)
    (by rw [hM]; exact hRank) (by rw [hM]; exact hX) (by rw [hM]; exact hY)
  refine ⟨q,u,hu,?_,?_,?_⟩
  · intro φ
    exact (hNext (L.G φ)).trans (hOld φ)
  · intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨p,rfl⟩ | rfl
    · funext i
      change g7PathEval (R q).D u hu (Fin.lastCases (R q).x
        (fun j i => (R q).G (L.v (.inl (j,i)))) p.castSucc i) = _
      rw [Fin.lastCases_castSucc]
      exact (hNext (L.v (.inl (p,i)))).trans (congrFun hFree (.inl (p,i)))
    · change g7PathEval (R q).D u hu ∘ Fin.lastCases (R q).x
        (fun j i => (R q).G (L.v (.inl (j,i)))) (Fin.last 2) = _
      rw [Fin.lastCases_last]
      exact hK
  · intro j
    cases j using Fin.cases with
    | zero => exact hB
    | succ s =>
      have hh : s = 0 := Subsingleton.elim _ _
      subst s
      funext i
      exact (hNext (L.v (.inr i))).trans (congrFun hFree (.inr i))

#print axioms g2_special_nonradical_raw_charts0245
#print axioms g2_special_both_radical_raw_charts0245
end RectangularH3.ThirdG9
