import ThirdG9SpecialRawChart0245
import ThirdG9G2OneRadical0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

/-- Left-radical branch: retain exactly the two free original right
labels, and cover both shared-yβ rows and the xk radical on one base. -/
theorem g2_special_left_radical_raw_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d)) (ρ : ℕ) :
    ∃ C : (((Fin 2 ↪ Fin 2) × (Fin 2 ↪ Fin 2 × I)) × ((Fin ρ ↪ J) × (Fin ρ ↪ I))) →
      G2SpecialRawChart0245 d I J,
      (∀ q, (C q).n = m+Fintype.card (Fin 2 × J)+(Fintype.card (Fin 2 × I)-2)+(Fintype.card I-ρ)) ∧
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K),
        let f := g7PathEval d z hz
        let a := (M.map f).mulVec (Y 0)
        (M.map f).rank = ρ → (M.map f)ᵀ.mulVec (V 2)=0 → a ≠ 0 →
        (∀ u : Fin 2, dotProduct (V u.castSucc) a=0) →
        ∃ q, G2SpecialRawRead0245 d (C q) z hz V Y := by
  classical
  let e := Fintype.equivFin (Fin 2 × J)
  let L := g2FreeOriginalSlots0245 d e
  obtain ⟨R,hR⟩ := g2_actual_left_radical_charts0245 L.D (M.map L.G) (fun j => L.v (0,j)) ρ
  let C (q : ((Fin 2 ↪ Fin 2) × (Fin 2 ↪ Fin 2 × I)) × ((Fin ρ ↪ J) × (Fin ρ ↪ I))) :
      G2SpecialRawChart0245 d I J :=
    ⟨_,(R q).D,(R q).G.comp L.G,
      Fin.lastCases (R q).y (fun j i => (R q).x (j,i)),
      fun j k => (R q).G (L.v (j,k))⟩
  refine ⟨C,fun _ => rfl,?_⟩
  intro z hz V Y
  dsimp only
  intro hRank hX ha hT
  obtain ⟨t,ht,hFree,hOld⟩ := g2_free_original_slots_read0245 d e z hz (fun p => Y p.1 p.2)
  let g := g7PathEval L.D t ht
  let f := g7PathEval d z hz
  have hM : (M.map L.G).map g = M.map f := by ext i j; exact hOld _
  have hβ : g ∘ (fun j => L.v (0,j)) = Y 0 := by funext j; exact congrFun hFree (0,j)
  obtain ⟨q,u,hu,hNext,hV,hK⟩ := hR t ht (V ∘ Fin.castSucc) (V 2)
    (by rw [hM]; exact hRank) (by rw [hM]; exact hX)
    (by rw [hM,hβ]; exact ha) (by rw [hM,hβ]; exact hT)
  refine ⟨q,u,hu,?_,?_,?_⟩
  · intro φ
    exact (hNext (L.G φ)).trans (hOld φ)
  · intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨p,rfl⟩ | rfl
    · funext i
      change g7PathEval (R q).D u hu (Fin.lastCases (R q).y
        (fun j i => (R q).x (j,i)) p.castSucc i) = _
      rw [Fin.lastCases_castSucc]
      exact congrFun hV (p,i)
    · change g7PathEval (R q).D u hu ∘ Fin.lastCases (R q).y
        (fun j i => (R q).x (j,i)) (Fin.last 2) = _
      rw [Fin.lastCases_last]
      exact hK
  · intro j
    funext i
    exact (hNext (L.v (j,i))).trans (congrFun hFree (j,i))

/-- Right-radical branch: retain all three original left vectors and
append yβ radical then the exact additional yk test at the same xk. -/
theorem g2_special_right_radical_raw_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d)) (ρ : ℕ) :
    ∃ C : (((Fin ρ ↪ I) × (Fin ρ ↪ J)) × ((Fin 1 ↪ Fin 1) × (Fin 1 ↪ J))) →
      G2SpecialRawChart0245 d I J,
      (∀ q, (C q).n = m+Fintype.card (Fin 3 × I)+(Fintype.card J-ρ)+(Fintype.card J-1)) ∧
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (Y : Fin 2 → J → K),
        let f := g7PathEval d z hz
        let b := (M.map f).vecMul (V 2)
        (M.map f).rank = ρ → (M.map f).mulVec (Y 0)=0 → b ≠ 0 →
        dotProduct b (Y 1)=0 →
        ∃ q, G2SpecialRawRead0245 d (C q) z hz V Y := by
  classical
  let e := Fintype.equivFin (Fin 3 × I)
  let L := g2FreeOriginalSlots0245 d e
  obtain ⟨R,hR⟩ := g2_actual_right_radical_charts0245 L.D (M.map L.G) (fun i => L.v (2,i)) ρ
  let C (q : ((Fin ρ ↪ I) × (Fin ρ ↪ J)) × ((Fin 1 ↪ Fin 1) × (Fin 1 ↪ J))) :
      G2SpecialRawChart0245 d I J :=
    ⟨_,(R q).D,(R q).G.comp L.G,fun j i => (R q).G (L.v (j,i)),
      Fin.cases (R q).x (fun _ => (R q).y)⟩
  refine ⟨C,fun _ => rfl,?_⟩
  intro z hz V Y
  dsimp only
  intro hRank hY hb h4
  obtain ⟨t,ht,hFree,hOld⟩ := g2_free_original_slots_read0245 d e z hz (fun p => V p.1 p.2)
  let g := g7PathEval L.D t ht
  let f := g7PathEval d z hz
  have hM : (M.map L.G).map g = M.map f := by ext i j; exact hOld _
  have hK : g ∘ (fun i => L.v (2,i)) = V 2 := by funext i; exact congrFun hFree (2,i)
  obtain ⟨q,u,hu,hNext,hB,hY'⟩ := hR t ht (Y 0) (Y 1)
    (by rw [hM]; exact hRank) (by rw [hM]; exact hY)
    (by rw [hM,hK]; exact hb) (by rw [hM,hK]; exact h4)
  refine ⟨q,u,hu,?_,?_,?_⟩
  · intro φ
    exact (hNext (L.G φ)).trans (hOld φ)
  · intro j
    funext i
    exact (hNext (L.v (j,i))).trans (congrFun hFree (j,i))
  · intro j
    cases j using Fin.cases with
    | zero => exact hB
    | succ s =>
      have hh : s = 0 := Subsingleton.elim _ _
      subst s
      exact hY'

#print axioms g2_special_left_radical_raw_charts0245
#print axioms g2_special_right_radical_raw_charts0245
end RectangularH3.ThirdG9
