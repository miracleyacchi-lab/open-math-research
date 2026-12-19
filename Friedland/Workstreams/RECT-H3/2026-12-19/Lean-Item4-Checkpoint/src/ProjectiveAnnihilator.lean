import ProjectiveFactor

/-! A genuine dual of the marked record has unrestricted anchor rows
and tail rows in the selected second-axis span. In a chart where the
distinguished output is none, a zero-list theorem kills its full dual. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K H J D L : Type*} [Field K] [Fintype H] [Fintype J] [Fintype D]
  {A P T B U : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (P j)]
  [∀ j, Fintype (T j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]

abbrev Alpha (H J D K : Type*) := Option H → Option J → D → K
abbrev Beta (H L D K : Type*) := L → Option H → D → K

/-- The coefficient of a dual record on the original first/second-axis
cell. The missing selected coordinate maps exactly to the output column. -/
def coeff (w : J → H → K) (α : Alpha H J D K) (β : Beta H L D K)
    (j : Option J) (z : Option H ⊕ L) (d : D) : K :=
  z.elim (fun h => α h j d) (fun l =>
    j.elim (β l none d) (fun i => ∑ h, w i h * β l (some h) d))

def pullFrame (F : Matrix D (Option H ⊕ L) K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L) (j : J) :
    Matrix D (Charts A P T B j) K := of fun d z => F d (Equiv.sumCongr (aa j) (tt j) z)

/-- Componentwise vanishing of genuine duals of marked records, given
exact frame/owner, moving-second-mark and row-gauge equations. -/
theorem annihilator_zero
    (F : Matrix D (Option H ⊕ L) K) (x : ∀ j, U j ⊕ B j → Charts A P T B j → K)
    (aa : ∀ j, (A j ⊕ P j) ≃ Option H) (tt : ∀ j, (T j ⊕ B j) ≃ L)
    (w : J → H → K) (hw : FullEval w) (e : H ↪ J)
    (hn : NoList (pullFrame F aa tt) x aa tt w)
    (α : Alpha H J D K) (β : Beta H L D K)
    (v : ∀ j, U j ⊕ B j → D → K)
    (hzero : ∀ z d, coeff w α β none z d = 0)
    (hframe : ∀ j z d, coeff w α β (some j) (Equiv.sumCongr (aa j) (tt j) z) d =
      ∑ u, x j u z * v j u d)
    (hmove : ∀ j u, ∑ d, v j u d * (pullFrame F aa tt j *ᵥ x j u) d = 0)
    (hrow : ∀ h : H, ∀ t : J → K, (∀ i, ∑ j, w j i * t j = 0) →
      (fun j => ∑ d, α (some h) (some j) d * F d (.inl (some h))) ⬝ᵥ t = 0) :
    α = 0 ∧ β = 0 := by
  choose s hs using fun h => selected_scalar_list hw e _ (hrow h)
  let y : L → D → H → K := fun l d h => β l (some h) d
  have hl (j z d) : coeff w α β (some j) (Equiv.sumCongr (aa j) (tt j) z) d = 0 := by
    have hsa (j a h) (he : aa j a = some h) :
        phi (pullFrame F aa tt j) (x j) (v j) (.inr a) = ∑ i, w j i * s h i := by
      unfold phi
      simp only [Sum.elim_inr,← hframe,pullFrame,Matrix.of_apply]
      change (∑ d, α (aa j a) (some j) d * F d (.inl (aa j a))) = _
      rw [he]
      exact hs h j
    have hya (j t d) :
        phi (pullFrame F aa tt j) (x j) (v j) (.inl (t,d)) = ∑ i, w j i * y (tt j t) d i := by
      unfold phi
      simp only [Sum.elim_inl,← hframe]
      rfl
    have hv := (hn v s y hmove hsa hya).1
    rw [hframe,hv]
    simp
  have hcoef (j z d) : coeff w α β (some j) z d = 0 := by
    obtain ⟨z,rfl⟩ := (Equiv.sumCongr (aa j) (tt j)).surjective z
    exact hl j z d
  refine ⟨?_,?_⟩
  · funext h j d
    cases j with
    | none => exact hzero (.inl h) d
    | some j => exact hcoef j (.inl h) d
  · funext l h d
    cases h with
    | none => exact hzero (.inr l) d
    | some h =>
      have ht : (fun t => β l (some t) d) = 0 := hw e _ (fun i => hcoef (e i) (.inr l) d)
      exact congrFun ht h

#print axioms annihilator_zero
end
end RectangularH3.Projective
