import A4TwinLabels

/-! The two spare slopes may coincide: use one spare at a time for the
planar pivot.  Sum the two spare radial equations only after the pivot. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {P A C : Type*} [Fintype P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

theorem pivot (F : Probes ℂ A (P → ℂ) C)
    {h0 h1 : A} {s : Option P → ℂ} (hs : Function.Injective s)
    {Z : Labels P → C} {g : P → Fin 2} {v : SharedVar P → ℂ}
    (hspan : Submodule.span ℂ (Set.range (sharedRel v)) = ⊤)
    (aJ : Annihilates F (fun j => h0+s (forget j) • h1) (middle g v) Z)
    (y : P → ℂ) (z : C) (hz : z ∈ Submodule.span ℂ (Set.range Z)) :
    F h1 y z = 0 ∧ F h0 y z = 0 := by
  have slot (d : Fin 2) (i : Option P) :
      F h1 y (Z (pick d i)) = 0 ∧ F h0 y (Z (pick d i)) = 0 := by
    have h : Annihilates F (fun j => h0+s j • h1) (middle g v ∘ pick d) (Z ∘ pick d) := by
      refine ⟨fun j t => aJ.armA (pick d j) t,?_,?_⟩
      · intro j t
        simpa only [forget_pick,Function.comp_apply] using aJ.armB (pick d j) t
      · intro j t
        simpa only [forget_pick,Function.comp_apply] using aJ.armC (pick d j) t
    have htop : Submodule.span ℂ (Set.range (middle g v ∘ pick d)) = ⊤ := by
      apply top_unique
      conv_lhs => rw [← span_free v hspan]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨some i,rfl⟩
    exact plane_pivot_span F hs h htop y _ (Submodule.subset_span ⟨i,rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact slot 0 (some i)
    | inr d => exact slot d none
  · simp
  · rintro x y _ _ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    simp [h₁,h₂,h₃,h₄]
  · rintro r x _ ⟨h₁,h₂⟩
    simp [h₁,h₂]

theorem h_conormal [DecidableEq P] (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (Z : Labels P → C)
    (lam : P → ℂ) (s : Option P → ℂ) (hs : Function.Injective s)
    (g : P → Fin 2) (v : SharedVar P → ℂ) (color : P → Fin 2)
    (hk : HKills color s v) (hspan : Submodule.span ℂ (Set.range (sharedRel v)) = ⊤)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun j => h0+s (forget j) • h1+sharedV v (forget j) • g0) (middle g v) Z)
    (gzero : ∀ y z, F g0 y z=0)
    (π : C →ₗ[ℂ] (Fin 2 → ℂ)) (S : (Fin 2 → ℂ) →ₗ[ℂ] C)
    (hS : Function.RightInverse S π)
    (hz : π.ker ≤ Submodule.span ℂ (Set.range Z))
    (hI : ∀ p, π (I p) = pAxis (color p)) :
    (∀ y z, F h0 y z = 0) ∧ (∀ y z, F h1 y z = 0) := by
  have aJ' := erase_voice F aJ gzero
  have qp (y : P → ℂ) (z : C) :
      F h1 y z = F h1 y (S (π z)) ∧ F h0 y z = F h0 y (S (π z)) := by
    exact ⟨eval_of_section π S hS (F h1 y)
      (fun t ht => (pivot F hs hspan aJ' y t (hz ht)).1) z,
      eval_of_section π S hS (F h0 y)
      (fun t ht => (pivot F hs hspan aJ' y t (hz ht)).2) z⟩
  have radial (j : Option P) (z : C) : F (h0+s j • h1) (sharedRel v j) z = 0 := by
    cases j with
    | some p => exact aJ'.armC (.inl p) z
    | none =>
      rw [← mask_total g v,map_add,LinearMap.add_apply]
      have h (d : Fin 2) : F (h0+s none • h1) (middle g v (.inr d)) z=0 := aJ'.armC (.inr d) z
      rw [h 0,h 1,add_zero]
  let hvec (u : Fin 2) := if u=0 then h0 else h1
  let f : HCols P → ℂ := fun (u,p,d) => F (hvec u) (pAxis p) (S (pAxis d))
  have hf : f=0 := by
    apply hk f
    · intro p u
      have H := qp (pAxis p) (I p)
      rw [hI p] at H
      fin_cases u
      · exact H.2.symm.trans (aI.armA p h0)
      · exact H.1.symm.trans (aI.armA p h1)
    · intro j d
      have H := radial j (S (pAxis d))
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul] at H
      rw [swap_apply F h0,swap_apply F h1] at H
      exact H
  have hfull (u : Fin 2) (y : P → ℂ) (z : C) :
      F (hvec u) y z=0 := by
    have hw : F (hvec u) y z = F (hvec u) y (S (π z)) := by
      fin_cases u
      · exact (qp y z).2
      · exact (qp y z).1
    have hb (d : Fin 2) : F (hvec u) y (S (pAxis d)) = 0 := by
      rw [swap_apply]
      apply Finset.sum_eq_zero
      intro p _
      change y p * f (u,p,d) = 0
      rw [hf]
      exact mul_zero _
    rw [hw,p_expand (π z)]
    simp [map_smul,hb]
  exact ⟨hfull 0,hfull 1⟩

#print axioms h_conormal
end
end RectangularH3.OneSided.Twin
