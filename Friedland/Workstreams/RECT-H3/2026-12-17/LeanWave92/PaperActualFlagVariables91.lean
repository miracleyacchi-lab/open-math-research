import PaperFlagVariables91
import PaperSixActualTests91

/-! The very same assignment specializes all the normalized flag matrices
and all the free coordinates left after physical cell-pivot elimination. -/
namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped Matrix
variable {K E J P : Type} [Field K] [Fintype E] [Fintype J] [DecidableEq J]
  [Fintype P] [DecidableEq P]

abbrev Omitted91 {A B : Type} (e : A ↪ B) := {x : B // x ∉ Set.range e}

abbrev ActualFlagSlots91 {b g : Nat} (e : J ↪ E)
    (f : Fin 6 → (Fin g ↪ J)) (s : P ↪ J)
    (p : ∀ c : SixCell76 b, SixPort76 g c ↪ E) :=
  (Omitted91 e × J) ⊕ ((Σ i, Omitted91 (f i) × Fin g) ⊕
    ((Omitted91 s × P) ⊕ (Σ c, Omitted91 (p c))))

noncomputable def actualFlagAssignment91 {b g : Nat} {e : J ↪ E}
    {f : Fin 6 → (Fin g ↪ J)} {s : P ↪ J}
    {p : ∀ c : SixCell76 b, SixPort76 g c ↪ E}
    (Z : Matrix (Omitted91 e) J K)
    (G : ∀ i, Matrix (Omitted91 (f i)) (Fin g) K)
    (S : Matrix (Omitted91 s) P K) (z : SixCell76 b → E → K) :
    ActualFlagSlots91 e f s p → K :=
  Sum.elim (fun a => Z a.1 a.2) (Sum.elim (fun a => G a.1 a.2.1 a.2.2)
    (Sum.elim (fun a => S a.1 a.2) (fun a => z a.1 a.2.val)))

omit [Fintype E] in
theorem actual_flag_assignment91 {b g : Nat} (e : J ↪ E)
    (f : Fin 6 → (Fin g ↪ J)) (s : P ↪ J)
    (p : ∀ c : SixCell76 b, SixPort76 g c ↪ E)
    (Z : Matrix (Omitted91 e) J K)
    (G : ∀ i, Matrix (Omitted91 (f i)) (Fin g) K)
    (S : Matrix (Omitted91 s) P K) (z : SixCell76 b → E → K) :
    let x := actualFlagAssignment91 Z G S z
    let Z' := (pivotVariables91 e Sum.inl : Matrix E J (MvPolynomial (ActualFlagSlots91 e f s p) K))
    let G' := fun i => (pivotVariables91 (f i) (fun t => Sum.inr (Sum.inl ⟨i,t⟩)) :
      Matrix J (Fin g) (MvPolynomial (ActualFlagSlots91 e f s p) K))
    let S' := (pivotVariables91 s (fun t => Sum.inr (Sum.inr (Sum.inl t))) :
      Matrix J P (MvPolynomial (ActualFlagSlots91 e f s p) K))
    Z'.map (aeval x) = pivotGraph89 e Z ∧
      (∀ i, (G' i).map (aeval x) = pivotGraph89 (f i) (G i)) ∧
      (Z'*S').map (aeval x) = pivotGraph89 e Z * pivotGraph89 s S ∧
      (∀ (c : SixCell76 b) (j : Omitted91 (p c)),
        aeval x (X (Sum.inr (Sum.inr (Sum.inr ⟨c,j⟩))) :
          MvPolynomial (ActualFlagSlots91 e f s p) K) = z c j.val) := by
  dsimp only
  have hZ : (pivotVariables91 e Sum.inl :
      Matrix E J (MvPolynomial (ActualFlagSlots91 e f s p) K)).map
      (aeval (actualFlagAssignment91 Z G S z)) = pivotGraph89 e Z :=
    pivot_variables_eval91 e _ _
  refine ⟨hZ,fun i => pivot_variables_eval91 (f i) _ _, ?_, fun c j => ?_⟩
  · rw [Matrix.map_mul,hZ,pivot_variables_eval91]
    rfl
  · exact aeval_X _ _

#print axioms actual_flag_assignment91
end RectangularH3.Paper
