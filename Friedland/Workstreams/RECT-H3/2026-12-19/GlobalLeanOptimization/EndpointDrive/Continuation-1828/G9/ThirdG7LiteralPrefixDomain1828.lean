import ThirdG7PrefixStepPath1759
import ThirdG7PathDenominator1759

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial

structure G7LiteralPrefixPivots (P A : Type*) (p q : ℕ) where
  u : Fin p ↪ P
  v : Fin p ↪ A
  s : Fin q ↪ A
  t : Fin q ↪ P
  rr : Fin (p+q) → Fin p ⊕ Fin q
  cc : Fin (p+q) ↪ P

variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T] {m : ℕ}

noncomputable def g7PrefixPivotDetTape {A : Type*} {p q : ℕ}
    (d : MvPolynomial (Fin m) K) (L : Matrix P A (Localization.Away d))
    (R : Matrix A P (Localization.Away d))
    (c : G7LiteralPrefixPivots P A p q) : Fin 3 → Localization.Away d := by
  classical
  let W : Matrix (Fin p ⊕ Fin q) P (Localization.Away d) :=
    Sum.elim (fun i j => if c.u i = j then 1 else 0) (R.submatrix c.s id)
  exact ![(L.submatrix c.u c.v).det, (R.submatrix c.s c.t).det, (W.submatrix c.rr c.cc).det]

omit [Fintype I] [Fintype J] [Fintype P] [Fintype T] [LinearOrder T] in
theorem g7_prefix_pivot_tape_eval {A : Type*} {p q : ℕ}
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (L : Matrix P A (Localization.Away d)) (R : Matrix A P (Localization.Away d))
    (c : G7LiteralPrefixPivots P A p q) (i : Fin 3) :
    g7PathEval d z hd (g7PrefixPivotDetTape d L R c i) =
      (![ ((L.map (g7PathEval d z hd)).submatrix c.u c.v).det,
          ((R.map (g7PathEval d z hd)).submatrix c.s c.t).det,
          ((g7StackRows ((R.map (g7PathEval d z hd)).submatrix c.s id) c.u).submatrix c.rr c.cc).det ] : Fin 3 → K) i := by
  classical
  let f := g7PathEval d z hd
  fin_cases i
  · change f (L.submatrix c.u c.v).det = _
    rw [f.map_det]
    rfl
  · change f (R.submatrix c.s c.t).det = _
    rw [f.map_det]
    rfl
  · let W : Matrix (Fin p ⊕ Fin q) P (Localization.Away d) :=
      Sum.elim (fun i j => if c.u i = j then 1 else 0) (R.submatrix c.s id)
    change f (W.submatrix c.rr c.cc).det =
      ((g7StackRows ((R.map f).submatrix c.s id) c.u).submatrix c.rr c.cc).det
    rw [f.map_det]
    congr 1
    ext a b
    change f (W (c.rr a) (c.cc b)) =
      g7StackRows ((R.map f).submatrix c.s id) c.u (c.rr a) (c.cc b)
    cases h : c.rr a with
    | inl l =>
        change f (if c.u l = c.cc b then 1 else 0) = (if c.u l = c.cc b then 1 else 0)
        by_cases hh : c.u l = c.cc b <;> simp [hh]
    | inr r => rfl

/-- One actual ordered donor zero locus; all its literal prefix readback
pivots can be made units simultaneously with no additional free slot. -/
theorem g7_all_literal_prefix_domains
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (sel : T → Prop) [DecidablePred sel]
    (U : T → I → K) (V : T → J → K)
    (hdiag : ∀ j, dotProduct (U j) (M *ᵥ V j) = 0)
    (hstar : ∀ i j, i < j → sel i →
      dotProduct (U i) (M *ᵥ V j) = 0 ∧ dotProduct (U j) (M *ᵥ V i) = 0)
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (L : (j : T) → Matrix P (EarlierChosen sel j) (Localization.Away d))
    (R : (j : T) → Matrix (EarlierChosen sel j) P (Localization.Away d))
    (hL : ∀ j, (L j).map (g7PathEval d z hd) = g7PrefixL M c sel U j)
    (hR : ∀ j, (R j).map (g7PathEval d z hd) = g7PrefixR M r c sel V j) :
    ∃ (C : ∀ j, G7LiteralPrefixPivots P (EarlierChosen sel j)
         (g7PrefixL M c sel U j).rank (g7PrefixR M r c sel V j).rank)
      (a : MvPolynomial (Fin m) K),
      eval z (d*a) ≠ 0 ∧
      ∀ j i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a) (g7PrefixPivotDetTape d (L j) (R j) (C j) i)) := by
  classical
  have hex (j : T) : ∃ C : G7LiteralPrefixPivots P (EarlierChosen sel j)
      (g7PrefixL M c sel U j).rank (g7PrefixR M r c sel V j).rank,
      ∀ i, g7PathEval d z hd (g7PrefixPivotDetTape d (L j) (R j) C i) ≠ 0 := by
    obtain ⟨u,v,s,t,rr,cc,_,hu,hv,hw,_⟩ :=
      g7_every_original_prefix_pivot M r c hr hp sel U V hdiag hstar j
    refine ⟨⟨u,v,s,t,rr,cc⟩,?_⟩
    intro i
    rw [g7_prefix_pivot_tape_eval,hL,hR]
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  choose C hC using hex
  let f : T × Fin 3 → Localization.Away d :=
    fun q => g7PrefixPivotDetTape d (L q.1) (R q.1) (C q.1) q.2
  obtain ⟨a,ha,hu⟩ := g7_path_common_open d z hd f (fun q => hC q.1 q.2)
  exact ⟨C,a,ha,fun j i => hu (j,i)⟩

#print axioms g7_all_literal_prefix_domains
end RectangularH3.ThirdG9
