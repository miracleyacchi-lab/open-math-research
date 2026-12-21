import X2ActualHornerMoment0203
import X2LiteralDonor0134

namespace RectangularH3.X2
open scoped BigOperators

variable {k B E I J : Type*} [Field k] [Fintype B]

/-- The derivative-diagonal uses only an original ordinary column.
For an extra receiver label the coefficient is zero. -/
noncomputable def primaryQuarticDiagonal0245 (D : LiteralDonor0134 k B E I J)
    (h : B ⊕ E) (w : B → k) : k := by
  classical
  exact ∑ j, if (Sum.inl j : B ⊕ E) = h then w j * (4 * (D.slope h)^3 - 1) else 0

theorem quartic_primary_diagonal_read_0245 (D : LiteralDonor0134 k B E I J)
    (hs : Function.Injective D.slope)
    (hv : ∀ l, D.speed l = quarticSpeed0203 (D.slope l))
    (h : B ⊕ E) (w : B → k) (q : I × J) :
    primaryDifference0134 D h w q + primaryQuarticDiagonal0245 D h w * ordinary0134 D h q =
      (∑ j, (w j * quarticRatio0203 (D.slope (.inl j)) (D.slope h)) * D.y (.inl j) q.1) * D.z h q.2 := by
  classical
  let corr (j : B) := if (Sum.inl j : B ⊕ E)=h then
    (w j * (4*(D.slope h)^3-1)) * D.y (.inl j) q.1 else 0
  have hc : primaryQuarticDiagonal0245 D h w * ordinary0134 D h q =
      (∑ j, corr j) * D.z h q.2 := by
    change (∑ j : B, if (Sum.inl j : B ⊕ E)=h then w j*(4*(D.slope h)^3-1) else 0) *
      (D.y h q.1 * D.z h q.2) = _
    rw [← mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : (Sum.inl j : B ⊕ E) = h
    · simp [corr,he]
    · simp [corr,he]
  rw [primaryDifference0134,hc,← add_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : (Sum.inl j : B ⊕ E) = h
  · subst h
    simp [corr,quarticRatio0203]
  · have hn : D.slope (.inl j) ≠ D.slope h := hs.ne he
    simp [corr,he,quarticRatio0203,hn,hv]

/-- Equation (71) in the very same literal primary bank used by (78).
The Horner weights are independent of the chosen output-coordinate and
never place a coefficient on an extra mark. -/
theorem actual_primary_horner_71_0245 (D : LiteralDonor0134 k B E I J)
    (hs : Function.Injective D.slope)
    (hv : ∀ l, D.speed l = quarticSpeed0203 (D.slope l)) :
    ∃ d : ℕ → k, ∃ W : Fin (Fintype.card B) → B → k,
      ∀ a' : Fin (Fintype.card B), 3 ≤ a'.val →
        (∑ j, W a' j) = 0 ∧
        ∀ (coeff : ℕ → I → k),
          (∀ j : B, D.y (.inl j) = ∑ i : Fin (Fintype.card B),
            basicHorner0203 d (Fintype.card B) i (D.slope (.inl j)) • coeff i.val) →
          ∀ (h : B ⊕ E) (q : I × J),
          primaryDifference0134 D h (W a') q +
            primaryQuarticDiagonal0245 D h (W a') * ordinary0134 D h q =
          (((D.slope h ^ 3-1) • coeff a'.val +
              D.slope h ^ 2 • coeff (a'.val-1) +
              D.slope h • coeff (a'.val-2) + coeff (a'.val-3)) q.1) * D.z h q.2 := by
  obtain ⟨d,W,hh⟩ := actual_literal_formula71_0203 (V:=I → k)
    (fun j : B => D.slope (.inl j)) (hs.comp Sum.inl_injective)
  refine ⟨d,W,?_⟩
  intro a' ha
  refine ⟨(hh a' ha).1,?_⟩
  intro coeff hY h q
  rw [quartic_primary_diagonal_read_0245 D hs hv]
  have he := (hh a' ha).2 coeff (D.slope h)
  dsimp only at he
  simp_rw [← hY] at he
  have hr := congrFun he q.1
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hr
  rw [hr]

#print axioms quartic_primary_diagonal_read_0245
#print axioms actual_primary_horner_71_0245
end RectangularH3.X2
