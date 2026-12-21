import ThirdG7PairedAtFixedSlot2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  {m k : ℕ}

theorem g7_finite_paired_slots
    (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hpA : IsUnit (A.submatrix id c).det) (x : I → Localization.Away d)
    (e : ∀ j : {i // i ∉ Set.range c},
      {l : {i // i ∉ Set.range c} // l ≠ j} ≃ Fin k) :
    ∃ F : {i // i ∉ Set.range c} → G7PairedSlotData d I k,
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0)
        (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I) (r : S → Q ⊕ P)
        (_hp : (U.submatrix p id).det ≠ 0) (_hq : (Vᵀ.submatrix q id).det ≠ 0) (_hVU : V * U = 0)
        (_hA : A.map (g7PathEval d z hd) = (g7StackRows Uᵀ q).submatrix r id)
        (_hRank : (g7StackRows Uᵀ q).rank = Fintype.card S)
        (_hDet : ((g7StackRows Uᵀ q).submatrix r c).det ≠ 0)
        (_hx : V *ᵥ (fun i => g7PathEval d z hd (x i)) = 0)
        (_hxp : (fun i => g7PathEval d z hd (x i)) ∘ p = 0)
        (_hn : (fun i => g7PathEval d z hd (x i)) ≠ 0)
        (y : (g7LiteralStacked Uᵀ q).ker),
        dotProduct (fun i => g7PathEval d z hd (x i)) y.val = 0 →
        ∃ (j : {i // i ∉ Set.range c}) (s : Fin k → K)
          (h : eval (Fin.addCases z s) (F j).D ≠ 0),
          let f : Localization.Away (F j).D →ₐ[K] K :=
            @g7PathEval K _ (m+k) (F j).D (Fin.addCases z s) h
          (fun i => f ((F j).G (x i))) = (fun i => g7PathEval d z hd (x i)) ∧
          f ∘ (F j).y = y.val ∧
          ∀ v : Localization.Away d, f ((F j).G v) = g7PathEval d z hd v  := by
  classical
  have hF (j : {i // i ∉ Set.range c}) :=
    g7_paired_at_fixed_slot (P := Q) (Q := P) d A c hpA x j (e j)
  let F (j : {i // i ∉ Set.range c}) : G7PairedSlotData d I k := Classical.choose (hF j)
  refine ⟨F,?_⟩
  intro z hd U V p q r hp hq hVU hA hRank hDet hx hxp hn y hxy
  obtain ⟨j,hTest⟩ := g7_choose_actual_symbolic_diagonal d z hd A c hpA U V p q r hp hq
    hVU hA hRank hDet x hx hxp hn
  obtain ⟨h,hy,hg⟩ := Classical.choose_spec (hF j) z hd hTest Uᵀ q r hA hRank hDet y hxy
  exact ⟨j,fun i => y.val ((e j).symm i).val.val,h,funext (fun i => hg (x i)),hy,hg⟩

#print axioms g7_finite_paired_slots
end RectangularH3.ThirdG9
