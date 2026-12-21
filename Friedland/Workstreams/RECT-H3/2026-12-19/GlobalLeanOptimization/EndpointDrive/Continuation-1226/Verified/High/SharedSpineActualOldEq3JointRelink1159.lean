import SharedSpineNormalAffineGenuineSchubertRelink1159

namespace RectangularH3.SharedSpine
open Matrix Module LinearMap
variable {K D B I : Type} [Field K] [Fintype D] [DecidableEq D] [DecidableEq B] [DecidableEq I]
variable {b₀ k f d : ℕ}

/-- The old, labelled numeric H_i columns represented as genuine core
covectors, before the ordinary scalar extension. -/
noncomputable def affineOldCoreCovector
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K) (i : Fin k) (l : Fin d) :
    Dual K ((Fin b₀ → K) × (D → K)) :=
  (fixedPCovectorOfRow (fun y => H i (.inl y) l)).coprod
    (fixedPCovectorOfRow (fun y => H i (.inr y) l))

omit [DecidableEq D] in
theorem affineOldCoreCovector_comp_first
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K) (i : Fin k) (l : Fin d) :
    (affineOldCoreCovector H i l).comp (LinearMap.inl K (Fin b₀ → K) (D → K)) =
      fixedPCovectorOfRow (fun y => H i (.inl y) l) := by
  apply LinearMap.ext
  intro y
  simp [affineOldCoreCovector]

omit [DecidableEq D] [DecidableEq B] [DecidableEq I] in
/-- Literal Eq.(3) is precisely the joint linear independence in the
same old numeric H charts needed by the scalar solves. No basis outside
the old columns is introduced; the own cutoff complement is a reorder. -/
theorem affine_normal_eq3_supplies_scalar_joint
    (hfd : f ≤ d) (batch : Fin k → B) (row : B ↪ I)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K)
    (split : ∀ j : Fin k, Fin f ⊕ {l : I // l ≠ row (batch j)} ≃ Fin d)
    (hleft : ∀ j a, split j (.inl a) = Fin.castLE hfd a)
    (hH : ∀ i : Fin k, LinearIndependent K (fun l y => H i (.inl y) l))
    (hCross : ∀ (j : Fin k) (g : B), g ≠ batch j →
      LinearIndependent K (Sum.elim (fun l : Fin d => fun y => H j (.inl y) l)
        (fun t : {i : Fin k // batch i = g} × Fin f => fun y => H t.1.val (.inl y) (Fin.castLE hfd t.2)))) :
    ∀ (j : Fin k) (l : I), l ≠ row (batch j) →
      LinearIndependent K (Sum.elim
        (fun a => (affineOldCoreCovector H j (split j a)).comp (LinearMap.inl K (Fin b₀ → K) (D → K)))
        (fun (t : {i : Fin k // row (batch i) = l} × Fin f) =>
          (affineOldCoreCovector H t.1.val (split t.1.val (.inl t.2))).comp
            (LinearMap.inl K (Fin b₀ → K) (D → K)))) := by
  classical
  intro j l hl
  let F := fun (e : (Fin f ⊕ {l : I // l ≠ row (batch j)}) ⊕
      ({i : Fin k // row (batch i) = l} × Fin f)) =>
    e.elim (fun a => fun y : Fin b₀ => H j (.inl y) (split j a))
      (fun t => fun y => H t.1.val (.inl y) (Fin.castLE hfd t.2))
  have hEq : (Sum.elim
        (fun a => (affineOldCoreCovector H j (split j a)).comp (LinearMap.inl K (Fin b₀ → K) (D → K)))
        (fun (t : {i : Fin k // row (batch i) = l} × Fin f) =>
          (affineOldCoreCovector H t.1.val (split t.1.val (.inl t.2))).comp
            (LinearMap.inl K (Fin b₀ → K) (D → K)))) =
        fixedPCovectorOfRow ∘ F := by
    funext a
    rcases a with a | a
    · exact affineOldCoreCovector_comp_first H j (split j a)
    · rcases a with ⟨i,a⟩
      simp only [Sum.elim_inr,Function.comp_apply,F,hleft,affineOldCoreCovector_comp_first]
  rw [hEq]
  have hInj : Function.Injective (fixedPCovectorOfRow (K := K) (J := Fin b₀)) := by
    intro a b he
    funext t
    have hv := DFunLike.congr_fun he (Pi.single t 1)
    simpa only [fixedPCovectorOfRow_apply,dotProduct_single, mul_one] using hv
  have hLI : LinearIndependent K F := by
    by_cases h : l ∈ Set.range row
    · obtain ⟨g,rfl⟩ := h
      have hg : g ≠ batch j := fun he => hl (congrArg row he)
      let m : {i : Fin k // row (batch i) = row g} × Fin f → {i : Fin k // batch i = g} × Fin f :=
        fun t => (⟨t.1.val,row.injective t.1.property⟩,t.2)
      have hm : Function.Injective m := by
        rintro ⟨a,l⟩ ⟨b,q⟩ h
        exact Prod.ext (Subtype.ext (congrArg (fun t => t.1.val) h)) (congrArg (fun t : {i : Fin k // batch i = g} × Fin f => t.2) h)
      have hs := (hCross j g hg).comp (Sum.map (split j) m)
        (Sum.map_injective.mpr ⟨(split j).injective,hm⟩)
      convert hs using 1
      funext t
      cases t <;> rfl
    · let h' : IsEmpty ({i : Fin k // row (batch i) = l} × Fin f) :=
        ⟨fun p => h ⟨batch p.1.val,p.1.property⟩⟩
      let index := (Equiv.sumEmpty (Fin f ⊕ {l' : I // l' ≠ row (batch j)}) ({i : Fin k // row (batch i) = l} × Fin f)).trans (split j)
      have hs := (hH j).comp index index.injective
      convert hs using 1
      funext t
      rcases t with t | t
      · rfl
      · exact isEmptyElim t
  -- fixedPCovectorOfRow is the standard linear coordinate-dual map.
  let M : (Fin b₀ → K) →ₗ[K] Dual K (Fin b₀ → K) :=
    Fintype.linearCombination K (fun y => (LinearMap.proj y : (Fin b₀ → K) →ₗ[K] K))
  have hM : ⇑M = fixedPCovectorOfRow := by
    funext v
    apply LinearMap.ext
    intro y
    simp only [M,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.proj_apply,fixedPCovectorOfRow_apply,dotProduct]
  rw [← hM]
  have hMi : Function.Injective M := by rwa [hM]
  exact hLI.map' M (LinearMap.ker_eq_bot.mpr hMi)

#print axioms affine_normal_eq3_supplies_scalar_joint
end RectangularH3.SharedSpine
