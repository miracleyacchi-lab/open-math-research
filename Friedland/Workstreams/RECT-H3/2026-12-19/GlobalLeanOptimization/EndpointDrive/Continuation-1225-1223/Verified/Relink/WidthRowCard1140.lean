import WidthRowActual1140
namespace RectangularH3.WidthStep

/-- Every covered coordinate has a different original edge label. The
remaining coordinates have exactly the positive-part dimension in §5.3. -/
theorem partial_pick_card1140 {B E : Type*} [Fintype B] [Fintype E] [DecidableEq E]
    (p : E→Prop) [DecidablePred p] :
    ∃ f : B→Option E,
      (∀ b e, f b=some e → p e) ∧
      (∀ b b' e, f b=some e → f b'=some e → b=b') ∧
      Fintype.card { b // f b = none } = Fintype.card B-Fintype.card {e // p e} := by
  classical
  let d := Fintype.card {e // p e}
  let m := Fintype.card B
  let eb := Fintype.equivFin B
  let ee := Fintype.equivFin {e // p e}
  let f (b : B) : Option E :=
    if h : (eb b).val<d then some (ee.symm ⟨(eb b).val,h⟩).val else none
  have hf (b) : f b=none ↔ d≤(eb b).val := by
    dsimp only [f]
    split <;> simp_all
  refine ⟨f,?_,?_,?_⟩
  · intro b e he
    dsimp only [f] at he
    split at he
    next h =>
      have hh := Option.some.inj he
      rw [←hh]
      exact (ee.symm ⟨(eb b).val,h⟩).property
    next => cases he
  · intro b b' e he he'
    dsimp only [f] at he he'
    split at he
    next h =>
      split at he'
      next h' =>
        have hh := Subtype.ext ((Option.some.inj he).trans (Option.some.inj he').symm)
        have hv := congrArg Fin.val (ee.symm.injective hh)
        apply eb.injective
        exact Fin.ext hv
      next => cases he'
    next => cases he
  let equiv : {b // f b=none} ≃ Fin (m-d) :=
    { toFun := fun b=>⟨(eb b.val).val-d,by
        have h := (hf b.val).mp b.property
        have hl := (eb b.val).isLt
        omega⟩
      invFun := fun k=>⟨eb.symm ⟨k.val+d,by have h:=k.isLt;omega⟩,by
        apply (hf _).mpr
        rw [eb.apply_symm_apply]
        dsimp
        omega⟩
      left_inv := by
        intro b
        apply Subtype.ext
        apply eb.injective
        dsimp only
        rw [eb.apply_symm_apply]
        apply Fin.ext
        have h := (hf b.val).mp b.property
        change (eb b.val).val-d+d=(eb b.val).val
        omega
      right_inv := by
        intro k
        apply Fin.ext
        dsimp only
        rw [eb.apply_symm_apply]
        dsimp
        omega }
  simpa only [Fintype.card_fin] using Fintype.card_congr equiv

theorem row_surj_of_card1140 {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [DecidableEq A] [DecidableEq E]
    {inc : A→E→Prop} [DecidableRel inc] {s : A→ℂ}
    (hs : Function.Injective s) (i : A)
    (hD : Fintype.card B-Fintype.card {e // inc i e} +
      (Fintype.card C-Fintype.card {e // inc i e})+1 ≤ Fintype.card A-1) :
    ∃ x : WidthRaw E A B C→ℂ,
      Function.Surjective ((rowMatrix1140 inc s i).map (MvPolynomial.eval x)).mulVec := by
  classical
  obtain ⟨fB,hB,hiB,hcB⟩ := partial_pick_card1140 (B:=B) (inc i)
  obtain ⟨fC,hC,hiC,hcC⟩ := partial_pick_card1140 (B:=C) (inc i)
  have hcard : Fintype.card (RowIndex {b // fB b=none} {c // fC c=none}) ≤
      Fintype.card {j // j≠i} := by
    simp only [RowIndex,Fintype.card_sum,Fintype.card_unit,hcB,hcC,
      Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact row_surj_from_picks1140 hs i fB fC hB hC hiB hiC pick

#print axioms partial_pick_card1140
#print axioms row_surj_of_card1140
end RectangularH3.WidthStep
