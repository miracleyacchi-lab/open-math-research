import ThirdG7LiteralFixedPivot2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J : Type*} [Field K] [DecidableEq I] {m p q : ℕ}

def g7StackAtRing {R Q P : Type*} [CommRing R]
    (M : Matrix Q I R) (r : P → I) : Matrix (P ⊕ Q) I R :=
  Sum.elim (fun a b => if r a = b then 1 else 0) M

/-- These are literal entries of the two stacked frames, including the
coordinate equations, not merely a comparison of their ranks. -/
theorem g7_stack_at_ring_map {R R' P Q : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (M : Matrix Q I R) (r : P → I) :
    (g7StackAtRing M r).map f = g7StackAtRing (M.map f) r := by
  ext i j
  cases i with
  | inl i =>
    change f (if r i = j then 1 else 0) = (if r i = j then 1 else 0)
    by_cases h : r i = j <;> simp [h]
  | inr i => rfl

noncomputable def g7LeftPrefixStack (d : MvPolynomial (Fin m) K)
    (R : Matrix J I (Localization.Away d)) (C : G7LiteralFixedPivot I J p q) :
    Matrix (Fin (p+q)) I (Localization.Away d) :=
  (g7StackAtRing (R.submatrix C.c.s id) C.c.u).submatrix C.c.rr id

noncomputable def g7RightPrefixStack (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (C : G7LiteralFixedPivot I J p q) :
    Matrix (Fin (q+p)) I (Localization.Away d) :=
  (g7StackAtRing (L.submatrix id C.c.v)ᵀ C.c.t).submatrix C.rr id

theorem g7_left_prefix_stack_readback (d : MvPolynomial (Fin m) K)
    (R : Matrix J I (Localization.Away d)) (C : G7LiteralFixedPivot I J p q)
    (z : Fin m → K) (hd : eval z d ≠ 0) :
    let f := g7PathEval d z hd
    (g7LeftPrefixStack d R C).map f =
      (g7StackRows ((R.map f).submatrix C.c.s id) C.c.u).submatrix C.c.rr id := by
  dsimp only
  have he := g7_stack_at_ring_map (g7PathEval d z hd).toRingHom
    (R.submatrix C.c.s id) C.c.u
  exact congrArg (fun M => M.submatrix C.c.rr id) he

theorem g7_right_prefix_stack_readback (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (C : G7LiteralFixedPivot I J p q)
    (z : Fin m → K) (hd : eval z d ≠ 0) :
    let f := g7PathEval d z hd
    (g7RightPrefixStack d L C).map f =
      (g7StackRows ((L.map f).submatrix id C.c.v)ᵀ C.c.t).submatrix C.rr id := by
  dsimp only
  have he := g7_stack_at_ring_map (g7PathEval d z hd).toRingHom
    (L.submatrix id C.c.v)ᵀ C.c.t
  exact congrArg (fun M => M.submatrix C.rr id) he

/-- The evaluated pivot obligations for the finite branch are those of
the actual old-basis and stacked determinants. This makes the selected
left and right rational representatives available to the same consumer. -/
theorem g7_literal_frame_units (d a : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (R : Matrix J I (Localization.Away d))
    (C : G7LiteralFixedPivot I J p q)
    (hU : ∀ i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
       (P := Localization.Away (d*a)) d a) (g7PrefixPivotDetTape d L R C.c i)))
    (hV : IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
       (P := Localization.Away (d*a)) d a) (g7RightStackedTape d L C.c C.rr C.cc))) :
    let g : Localization.Away d →+* Localization.Away (d*a) :=
      IsLocalization.Away.awayToAwayRight d a
    IsUnit ((((g7LeftPrefixStack d R C).map g).submatrix id C.c.cc).det) ∧
    IsUnit ((((g7RightPrefixStack d L C).map g).submatrix id C.cc).det) := by
  dsimp only
  let g : Localization.Away d →+* Localization.Away (d*a) :=
    IsLocalization.Away.awayToAwayRight d a
  constructor
  · change IsUnit (g.mapMatrix ((g7LeftPrefixStack d R C).submatrix id C.c.cc)).det
    rw [← g.map_det]
    exact hU (2 : Fin 3)
  · change IsUnit (g.mapMatrix ((g7RightPrefixStack d L C).submatrix id C.cc)).det
    rw [← g.map_det]
    exact hV

/-- The literal right matrix meets the rank input to the paired
branch on the same specialization. No second chart is required. -/
theorem g7_right_prefix_rank_from_tape [Fintype I]
    (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (C : G7LiteralFixedPivot I J p q)
    (z : Fin m → K) (hd : eval z d ≠ 0)
    (h : g7PathEval d z hd (g7RightStackedTape d L C.c C.rr C.cc) ≠ 0) :
    let f := g7PathEval d z hd
    let M := g7StackRows ((L.map f).submatrix id C.c.v)ᵀ C.c.t
    M.rank = Fintype.card (Fin (q+p)) ∧ (M.submatrix C.rr C.cc).det ≠ 0 := by
  dsimp only
  let M := g7StackRows ((L.map (g7PathEval d z hd)).submatrix id C.c.v)ᵀ C.c.t
  rw [g7_right_stacked_tape_eval] at h
  refine ⟨?_,h⟩
  apply le_antisymm
  · simpa only [Fintype.card_sum,Fintype.card_fin] using M.rank_le_card_height
  · rw [← Matrix.rank_of_det_ne_zero h]
    exact M.rank_submatrix_le C.rr C.cc

#print axioms g7_left_prefix_stack_readback
#print axioms g7_right_prefix_stack_readback
#print axioms g7_literal_frame_units
#print axioms g7_right_prefix_rank_from_tape
end RectangularH3.ThirdG9
