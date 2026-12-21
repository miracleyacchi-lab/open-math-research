import ThirdG7RightPrefixDomain1828
import ThirdG7UniformPathOpen1854

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial

/-- Literal discrete choices at a fixed pair of old prefix ranks.  The
indices never include a numerical point or a physical vector. -/
structure G7LiteralFixedPivot (I J : Type*) (p q : ℕ) where
  c : G7LiteralPrefixPivots I J p q
  rr : Fin (q+p) → Fin q ⊕ Fin p
  cc : Fin (q+p) ↪ I

instance {I J : Type*} [Finite I] [Finite J] (p q : ℕ) :
    Finite (G7LiteralFixedPivot I J p q) := by
  classical
  apply Finite.of_injective (f := fun C : G7LiteralFixedPivot I J p q =>
    (C.c.u, C.c.v, C.c.s, C.c.t, C.c.rr, C.c.cc, C.rr, C.cc))
  intro C D h
  cases C with
  | mk C ri ci =>
    cases D with
    | mk D rj cj =>
      cases C
      cases D
      simp_all

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] {m p q : ℕ}

noncomputable def g7FixedPivotValues (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (R : Matrix J I (Localization.Away d))
    (P : G7LiteralFixedPivot I J p q) : Fin 3 ⊕ Unit → Localization.Away d :=
  Sum.elim (g7PrefixPivotDetTape d L R P.c) (fun _ => g7RightStackedTape d L P.c P.rr P.cc)

omit [Fintype I] in
/-- For a literal discrete pivot code, all four original tests are
inverted by one denominator chosen before specializing. -/
theorem g7_fixed_literal_pivot_open (d : MvPolynomial (Fin m) K)
    (L : Matrix I J (Localization.Away d)) (R : Matrix J I (Localization.Away d))
    (P : G7LiteralFixedPivot I J p q) :
    ∃ a : MvPolynomial (Fin m) K,
      (∀ (z : Fin m → K) (hd : eval z d ≠ 0),
        (∀ i, g7PathEval d z hd (g7PrefixPivotDetTape d L R P.c i) ≠ 0) →
        g7PathEval d z hd (g7RightStackedTape d L P.c P.rr P.cc) ≠ 0 →
        eval z (d*a) ≠ 0) ∧
      (∀ i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
         (P := Localization.Away (d*a)) d a) (g7PrefixPivotDetTape d L R P.c i))) ∧
      IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
         (P := Localization.Away (d*a)) d a) (g7RightStackedTape d L P.c P.rr P.cc)) := by
  obtain ⟨a,hD,hU⟩ := g7_fixed_path_open d (g7FixedPivotValues d L R P)
  refine ⟨a,?_,fun i => hU (.inl i), hU (.inr ())⟩
  intro z hd hL hR
  exact hD z hd (Sum.rec hL (fun _ => hR))

#print axioms g7_fixed_literal_pivot_open
end RectangularH3.ThirdG9
