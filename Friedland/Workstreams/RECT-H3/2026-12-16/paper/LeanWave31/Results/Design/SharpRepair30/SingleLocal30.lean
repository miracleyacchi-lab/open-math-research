import HeteroReindex26

namespace RectangularH3.ShortPencil.Steiner.Directed.Single
open MvPolynomial
noncomputable section
def mark {t : ℕ} (_ : Fin t) (_ : Fin 1) : ℂ := 1

theorem scaled {I J : Type} [DecidableEq I] [DecidableEq J] {t : ℕ}
    (S : Submodule ℂ (I × J × Fin 1 → ℂ)) {i : I} {j : J} {k : Fin t}
    (h : cell i j (mark k) ∈ S) (w : Fin 1 → ℂ) : cell i j w ∈ S := by
  convert S.smul_mem (w 0) h using 1
  funext ⟨u,v,l⟩
  change _ = (w 0 • cell i j (mark k)) (u,v,l)
  have hl : l=0 := Subsingleton.elim _ _
  simp only [hl,cell,ten,mark,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_local {a b r t : ℕ} (ha : t≤a) (hb : t≤b)
    (hcost : t+(a-t)*(b-t)≤r) (q : Fin t ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q mark).map (eval p)).mulVec := by
  classical
  let A : (Fin t ⊕ Fin (a-t)) ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let B : (Fin t ⊕ Fin (b-t)) ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have hc : Fintype.card (Fin (a-t) × Fin (b-t)) ≤ r-Fintype.card (Fin t) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    omega
  refine Hetero.reindex_local A B q mark <|
    Hetero.slice q mark Sum.inl Sum.inl (fun k => e (.inr k.1))
      (fun k => e (.inr k.2)) hc ?_
  rintro S left right _ prod (i|i) j w
  · exact scaled S (left i j) w
  rcases j with j|j
  · exact scaled S (right _ j) w
  · exact prod (i,j) w

#print axioms actual_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Single
