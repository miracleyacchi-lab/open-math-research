import ThirdG7LiteralPrefixDomain1828

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial Module

variable {K P T : Type*} [Field K] [Fintype P] [DecidableEq P] [Fintype T]
  [LinearOrder T] {m : ℕ}

noncomputable def g7RightStackedTape {A : Type*} {p q : ℕ}
    (d : MvPolynomial (Fin m) K) (L : Matrix P A (Localization.Away d))
    (C : G7LiteralPrefixPivots P A p q) (rr : Fin (q+p) → Fin q ⊕ Fin p)
    (cc : Fin (q+p) ↪ P) : Localization.Away d := by
  classical
  let W : Matrix (Fin q ⊕ Fin p) P (Localization.Away d) :=
    Sum.elim (fun i j => if C.t i = j then 1 else 0) (L.submatrix id C.v)ᵀ
  exact (W.submatrix rr cc).det

omit [Fintype P] [Fintype T] [LinearOrder T] in
theorem g7_right_stacked_tape_eval {A : Type*} {p q : ℕ}
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (L : Matrix P A (Localization.Away d)) (C : G7LiteralPrefixPivots P A p q)
    (rr : Fin (q+p) → Fin q ⊕ Fin p) (cc : Fin (q+p) ↪ P) :
    g7PathEval d z hd (g7RightStackedTape d L C rr cc) =
      ((g7StackRows ((L.map (g7PathEval d z hd)).submatrix id C.v)ᵀ C.t).submatrix rr cc).det := by
  classical
  let f := g7PathEval d z hd
  let W : Matrix (Fin q ⊕ Fin p) P (Localization.Away d) :=
    Sum.elim (fun i j => if C.t i = j then 1 else 0) (L.submatrix id C.v)ᵀ
  change f (W.submatrix rr cc).det = _
  rw [f.map_det]
  congr 1
  ext a b
  change f (W (rr a) (cc b)) =
    g7StackRows ((L.map f).submatrix id C.v)ᵀ C.t (rr a) (cc b)
  cases h : rr a with
  | inl l =>
      change f (if C.t l = cc b then 1 else 0) = (if C.t l = cc b then 1 else 0)
      by_cases hl : C.t l = cc b <;> simp [hl]
  | inr r => rfl

/-- Choose the right representative pivot using exactly the old U/V
basis choices fixed for the left prefix chart, then invert the four
physical pivots on a common path denominator. -/
theorem g7_paired_prefix_domains
    (sel : T → Prop) [DecidablePred sel] (d : MvPolynomial (Fin m) K)
    (z : Fin m → K) (hd : eval z d ≠ 0)
    (L : (j : T) → Matrix P (EarlierChosen sel j) (Localization.Away d))
    (R : (j : T) → Matrix (EarlierChosen sel j) P (Localization.Away d))
    (p q : T → ℕ) (C : ∀ j, G7LiteralPrefixPivots P (EarlierChosen sel j) (p j) (q j))
    (hOrth : ∀ j, (R j).map (g7PathEval d z hd) * (L j).map (g7PathEval d z hd) = 0)
    (hOld : ∀ j i, g7PathEval d z hd (g7PrefixPivotDetTape d (L j) (R j) (C j) i) ≠ 0) :
    ∃ (rr : ∀ j, Fin (q j+p j) → Fin (q j) ⊕ Fin (p j))
      (cc : ∀ j, Fin (q j+p j) ↪ P) (a : MvPolynomial (Fin m) K),
      eval z (d*a) ≠ 0 ∧
      (∀ j i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a) (g7PrefixPivotDetTape d (L j) (R j) (C j) i))) ∧
      (∀ j, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a) (g7RightStackedTape d (L j) (C j) (rr j) (cc j)))) := by
  classical
  let f := g7PathEval d z hd
  have hx (j : T) : ∃ (rr : Fin (q j+p j) → Fin (q j) ⊕ Fin (p j))
      (cc : Fin (q j+p j) ↪ P),
      f (g7RightStackedTape d (L j) (C j) rr cc) ≠ 0 := by
    let U := ((L j).map f).submatrix id (C j).v
    let V := ((R j).map f).submatrix (C j).s id
    have hU : (U.submatrix (C j).u id).det ≠ 0 := by
      have he := hOld j 0
      rw [g7_prefix_pivot_tape_eval] at he
      exact he
    have hV : (Vᵀ.submatrix (C j).t id).det ≠ 0 := by
      have he := hOld j 1
      rw [g7_prefix_pivot_tape_eval] at he
      change (((((R j).map f).submatrix (C j).s (C j).t))ᵀ).det ≠ 0
      rwa [Matrix.det_transpose]
    have hVU : V * U = 0 := by
      ext i j'
      change ((R j).map f * (L j).map f) ((C j).s i) ((C j).v j') = 0
      rw [hOrth]
      rfl
    have hUV : Uᵀ * Vᵀ = 0 := by rw [← Matrix.transpose_mul,hVU,Matrix.transpose_zero]
    have hr : (Uᵀ).rank = Fintype.card (Fin (p j)) := by
      have h' : (Uᵀ.submatrix id (C j).u).det ≠ 0 := by
        change ((U.submatrix (C j).u id)ᵀ).det ≠ 0
        rwa [Matrix.det_transpose]
      apply le_antisymm (Uᵀ).rank_le_card_height
      rw [← Matrix.rank_of_det_ne_zero h']
      exact (Uᵀ).rank_submatrix_le id _
    have honto : Function.Surjective (Uᵀ).mulVecLin := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rwa [← Matrix.rank, Module.finrank_pi]
    obtain ⟨rr,cc,_,hh,_⟩ := g7_actual_stacked_pivot Uᵀ Vᵀ (C j).t hV hUV honto
    have hdims : Fintype.card (Fin (q j)) + Fintype.card (Fin (p j)) = q j + p j := by simp
    let e := finCongr hdims.symm
    let cc' := e.toEmbedding.trans cc
    refine ⟨rr ∘ e,cc',?_⟩
    change g7PathEval d z hd (g7RightStackedTape d (L j) (C j) (rr ∘ e) cc') ≠ 0
    rw [g7_right_stacked_tape_eval]
    change (((g7StackRows Uᵀ (C j).t).submatrix rr cc).submatrix e e).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact hh
  choose rr cc hC using hx
  let D : (T × Fin 3) ⊕ T → Localization.Away d :=
    Sum.elim (fun j => g7PrefixPivotDetTape d (L j.1) (R j.1) (C j.1) j.2)
      (fun j => g7RightStackedTape d (L j) (C j) (rr j) (cc j))
  have hD (i : (T × Fin 3) ⊕ T) : f (D i) ≠ 0 := by
    cases i with
    | inl j => exact hOld j.1 j.2
    | inr j => exact hC j
  obtain ⟨a,ha,hAll⟩ := g7_path_common_open d z hd D hD
  exact ⟨rr,cc,a,ha,fun j i => hAll (.inl (j,i)),fun j => hAll (.inr j)⟩

#print axioms g7_paired_prefix_domains
end RectangularH3.ThirdG9
