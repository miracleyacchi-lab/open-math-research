import X2QuarticChainRecovery0245
import X2QuarticChainSystem0245

namespace RectangularH3.X2

noncomputable def quarticEigenDiagonal0245 {H : Type*} (a : H → ℂ) :
    (H → ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun x j := a j * x j
  map_add' x y := by funext j; exact mul_add _ _ _
  map_smul' c x := by funext j; change a j * (c * x j) = c * (a j * x j); ring

/-- Feed the true polynomial rows of (71), normalized as in the paper,
to the chain trace. The finite label j is the actual receiving mark;
pre1/pre2/pre3 are precisely the three preceding coefficients after
removing their common scale, not independent new unknowns. The
boundary relations name the actual link and ordinary terminal. -/
theorem quartic_chain_trace_from_rows_0245
    {H E : Type*} [AddCommGroup E] [Module ℂ E]
    {q : ℕ} (len : Fin (q+1) → ℕ) (τ lam tag : H → ℂ)
    (hτ : ∀ j, τ j ^ 3 = 1) (hLam : ∀ j, lam j ≠ 0)
    (N : (H → ℂ) →ₗ[ℂ] E) (Z : Fin (q+1) → H → ℂ)
    (row : Fin (q+1) → ℕ → H → ℂ)
    (pre1 pre2 pre3 : Fin (q+1) → ℕ → H → ℂ)
    (link : Fin q → H → ℂ) (terminal : H → ℂ)
    (h0 : ∀ j, row j 0 = Z j)
    (hprevious : ∀ j i, i < len j → ∀ h,
      row j i h = pre1 j i h + (τ h)⁻¹ * pre2 j i h + ((τ h)^2)⁻¹ * pre3 j i h)
    (hphysical : ∀ j i, i < len j → ∀ h,
      normalizedChainRow0245 (τ h) (lam h) (tag h) 0
        (row j (i+1) h) (pre1 j i h) (pre2 j i h) (pre3 j i h) = 0)
    (hstartZero : N (Z 0) = 0)
    (hsteppedZero : ∀ j i, 0 < i → i ≤ len j → N (row j i) = 0)
    (hjoined : ∀ j, Z j.succ = link j +
      quarticEigenDiagonal0245 (fun h => (τ h)⁻¹) (row j.castSucc (len j.castSucc)))
    (hlinkZero : ∀ j, N (link j) = 0)
    (hfinish : terminal =
      -quarticEigenDiagonal0245 (fun h => (τ h)⁻¹) (row (Fin.last q) (len (Fin.last q))))
    (hterminalZero : N terminal = 0) :
    QuarticChainTrace0245 len (quarticEigenDiagonal0245 lam)
      (quarticEigenDiagonal0245 (fun h => (τ h)⁻¹)) N Z := by
  refine ⟨row,link,terminal,h0,?_,hstartZero,hsteppedZero,hjoined,hlinkZero,hfinish,hterminalZero⟩
  intro j i hi
  funext h
  have ht := (quartic_chain_origin_recover_0245 (τ h) (lam h) (tag h)
    (hτ h) (hLam h) (row j (i+1) h) (pre1 j i h) (pre2 j i h) (pre3 j i h)).mp
      (hphysical j i hi h)
  change row j (i+1) h = lam h * row j i h
  rw [hprevious j i hi h]
  exact ht

#print axioms quartic_chain_trace_from_rows_0245
end RectangularH3.X2
