import ThirdG9ActualG2Fourth0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

abbrev G2LeftSlots0245 (I : Type*) [Fintype I] := Fintype.card (Fin 3 × I) - 3
abbrev G2RightSlots0245 (J : Type*) [Fintype J] := Fintype.card J - 1

structure G2JointChart0245 (d : MvPolynomial (Fin m) K) (I J : Type*) [Fintype I] [Fintype J] where
  D : MvPolynomial (Fin (m+G2LeftSlots0245 I+G2RightSlots0245 J)) K
  G : Localization.Away d →+* Localization.Away D
  left : Fin 3 × I → Localization.Away D
  right : J → Localization.Away D

/-- Three shared-yβ equations and the xk,yk equation on the same physical
matrix M. Index 2 in the first chart is exactly xk retained in the
fourth equation. Both lifts preserve the same original raw coefficients. -/
theorem g2_actual_four_original_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d))
    (yβ : J → Localization.Away d) :
    ∃ C : ((Fin 3 ↪ Fin 3 × I) × (Fin 1 ↪ J)) → G2JointChart0245 d I J,
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (V : Fin 3 → I → K) (yk : J → K),
        let f := g7PathEval d z hz
        let a := (M.map f).mulVec (f ∘ yβ)
        let b := (M.map f).vecMul (V 2)
        a ≠ 0 → b ≠ 0 → (∀ u, dotProduct (V u) a=0) → dotProduct b yk=0 →
        ∃ q, ∃ (t : Fin (m+G2LeftSlots0245 I+G2RightSlots0245 J) → K)
          (ht : eval t (C q).D ≠ 0),
          let g := g7PathEval (C q).D t ht
          (∀ v, g ((C q).G v) = f v) ∧
          g ∘ (C q).left = (fun x => V x.1 x.2) ∧ g ∘ (C q).right = yk := by
  classical
  obtain ⟨L,hL⟩ := g2_actual_triple_original_charts0203 d M yβ
  have hNext (i : Fin 3 ↪ Fin 3 × I) :=
    g2_actual_fourth_original_charts0245 (L i).D (M.map (L i).G) (fun p => (L i).v (2,p))
  choose R hR using hNext
  let C (q : (Fin 3 ↪ Fin 3 × I) × (Fin 1 ↪ J)) : G2JointChart0245 d I J :=
    ⟨(R q.1 q.2).D,(R q.1 q.2).G.comp (L q.1).G,
      (R q.1 q.2).G ∘ (L q.1).v,(R q.1 q.2).v⟩
  refine ⟨C,?_⟩
  intro z hz V yk
  dsimp only
  intro ha hb htr h4
  obtain ⟨i,w,hw,hx,hOld⟩ := hL z hz V ha htr
  let g := g7PathEval (L i).D w hw
  let f := g7PathEval d z hz
  have hM : ((M.map (L i).G).map g) = M.map f := by ext a b; exact hOld _
  have hX : g ∘ (fun p => (L i).v (2,p)) = V 2 := by
    funext p
    exact congrFun hx (2,p)
  obtain ⟨j,t,ht,hY,hTrans⟩ := hR i w hw yk
    (by rw [hM,hX]; exact hb) (by rw [hM,hX]; exact h4)
  refine ⟨(i,j),t,ht,?_,?_,hY⟩
  · intro v
    exact (hTrans ((L i).G v)).trans (hOld v)
  · funext p
    exact (hTrans ((L i).v p)).trans (congrFun hx p)

#print axioms g2_actual_four_original_charts0245
end RectangularH3.ThirdG9
