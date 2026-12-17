import FourierMainLiteral131

/-! Dependence of the literal augmented matrix, rather than independent
rank tests on its summands, is the input to the verified Fourier recurrence. -/
namespace RectangularH3.FortyEight.Fourier.Main

open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

variable {O Tail : Type*} [Fintype O] [DecidableEq O] [AddCommGroup Tail] [Module ℂ Tail]
  {p q n s d : ℕ}

theorem mainPhysicalColumns_linearIndependent [NeZero p] [NeZero q]
    {xi zeta u : ℂ} (hx : xi^p=1) (hz : zeta^q=1)
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (hs : s ≤ p) (hd : d ≤ q) (hbudget : s*q+d*p ≤ p*q)
    (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2:ℝ))
    (lam η : Fin q → ℂ) (μ : Fin q → O → ℂ)
    (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (hw : ∀ k ∈ marked129 p s, w k ≠ 0 ∧ w k ≠ 1 ∧ ‖u*w k/(w k-1)‖ ≤ (1/2:ℝ))
    (hlam : ∀ j, lam j ≠ 0) (hη : ∀ j, η j ≠ 1)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (col : MainOwner O p s → Fin q)
    (hBase : ∀ (j : Fin q) (a : Fin p), xi^a.val=lam j → j=col (.inl a))
    (hExtra : ∀ (j : Fin q) (a : MainMarked p s), w a.val=η j → j=col (.inr (.inl a)))
    (hOrdinary : ∀ (o : O) (j : Fin q) (a : Fin p), v o a=μ j o → j=col (.inr (.inr (o,a))))
    (B : ∀ j, Module.Basis (Fin n) ℂ
      (LinearMap.ker (assembledColumn (Tail := Tail) (lam j) (η j) (u*zeta^j.val) (μ j)))) :
    LinearIndependent ℂ (mainPhysicalColumns (d := d) B col xi zeta w v) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let g : MainFree col → ℂ := fun t => f (.inr (.inr t))
  let r : Fin p × MainMarked q d → ℂ := fun t => f (.inr (.inl t))
  let b : CodedBaselineIndex (Fin p) (Fin q) n → ℂ := fun t => f (.inl t)
  let W : Fin p → Fin q → MainSpace O Tail := ∑ t, b t • baselineOfBases B t
  have hW : columnwise (fun j => assembledColumn (lam j) (η j) (u*zeta^j.val) (μ j)) W = 0 := by
    simp only [W,map_sum,map_smul,baselineOfBases_in_kernel,smul_zero,Finset.sum_const_zero]
  have hRaw : W + actualMainSum xi w v (baseCoeff col g) (extraCoeff col g)
        (radialCoeff zeta r) (ordinaryCoeff col g) = 0 := by
    rw [main_literal_expanded] at hf
    exact hf
  have hb : ∀ (j : Fin q) (a : Fin p), xi^a.val=lam j → baseCoeff col g j a=0 := by
    intro j a ha
    simp [baseCoeff,paddedOffCoeff,hBase j a ha]
  have he : ∀ j k, w k=η j → extraCoeff col g j k=0 := by
    intro j k hk
    by_cases h : k ∈ marked129 p s
    · simp [extraCoeff,h,paddedOffCoeff,hExtra j ⟨k,h⟩ hk]
    · simp [extraCoeff,h]
  have ho : ∀ o j a, v o a=μ j o → ordinaryCoeff col g o j a=0 := by
    intro o j a h
    simp [ordinaryCoeff,paddedOffCoeff,hOrdinary o j a h]
  have he' : ∀ k, k ∉ marked129 p s → ∀ j, extraCoeff col g j k=0 := by
    intro k h j
    simp [extraCoeff,h]
  obtain ⟨hβ,hγ,hδ,hrad,hx'⟩ := raw_main_relation_zero hx hz hxi hzeta hs hd hbudget hu hun lam η μ
    w v hw (baseCoeff col g) (extraCoeff col g) (radialCoeff zeta r) (ordinaryCoeff col g)
    (frequencyCoeff r) hlam hη hpiv hb he ho he' (fun _ _ => rfl) W hW hRaw
  have h0 : actualMainSum (Tail := Tail) xi w v (0 : Fin q → Fin p → ℂ) 0 0 0 = 0 := by
    funext a j
    simp [actualMainSum]
  have hW0 : W = 0 := by
    simpa only [hβ,hγ,hδ,hrad,h0,add_zero] using hRaw
  have hbf : ∀ t, b t = 0 :=
    (Fintype.linearIndependent_iff.mp (baselineOfBases_independent (I := Fin p) B)) b hW0
  have hgf : ∀ t, g t = 0 := mainArms_coeff_zero g hβ hγ hδ
  have hrf : ∀ t, r t = 0 := by
    intro t
    simpa [frequencyCoeff] using (hx' t.1 t.2.val t.2.property)
  rintro (t | t | t)
  · exact hbf t
  · exact hrf t
  · exact hgf t

#print axioms mainPhysicalColumns_linearIndependent
end
end RectangularH3.FortyEight.Fourier.Main
